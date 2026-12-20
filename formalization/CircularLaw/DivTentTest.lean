import CircularLaw.DivFlatColumns

/-!
# A bounded Lipschitz test for a macroscopic zero eigenvalue
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped ENNReal NNReal

variable {n : ℕ} {r : ℝ}

def tent (r : ℝ) (z : ℂ) := max (r - ‖z‖) 0

theorem tent_le (hr : 0 ≤ r) (z : ℂ) : |tent r z| ≤ r := by
  rw [tent,abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (norm_nonneg _)) hr

theorem tent_lipschitz (r : ℝ) : LipschitzWith 1 (tent r) := by
  apply LipschitzWith.max_const (f := fun z : ℂ => r - ‖z‖)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_one,one_mul,dist_eq_norm_sub,sub_sub_sub_cancel_left,abs_sub_comm]
  exact abs_norm_sub_norm_le x y

theorem circular_mass (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    circularMeasure.real (Metric.closedBall 0 r) = r^2 := by
  rw [Measure.real_def,circularMeasure,Measure.smul_apply,Measure.restrict_apply measurableSet_closedBall,
    Set.inter_eq_self_of_subset_left (Metric.closedBall_subset_closedBall hr1),Complex.volume_closedBall,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.pi_pos.le,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr, ENNReal.coe_toReal]
  change Real.pi⁻¹ * (r^2 * Real.pi) = r^2
  field_simp [Real.pi_pos.ne']

theorem tent_circular (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (∫ z, tent r z ∂circularMeasure) ≤ r^2 := by
  have hf : Integrable (tent r) circularMeasure :=
    Integrable.of_bound (tent_lipschitz r).continuous.aestronglyMeasurable r
      (Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (tent_le hr z))
  refine le_trans (integral_mono hf ((integrable_const (1 : ℝ)).indicator
    (measurableSet_closedBall (x := (0:ℂ)) (ε := r))) ?_) ?_
  · intro z
    by_cases h : z ∈ Metric.closedBall (0:ℂ) r
    · rw [Set.indicator_of_mem h]
      exact (le_abs_self _).trans ((tent_le hr z).trans hr1)
    rw [Set.indicator_of_notMem h]
    simp only [Metric.mem_closedBall,dist_zero_right,not_le] at h
    exact max_le (sub_nonpos.mpr h.le) le_rfl
  rw [integral_indicator_const _ measurableSet_closedBall,circular_mass hr hr1,smul_eq_mul,mul_one]

theorem tent_atom (A : Matrix (Fin n) (Fin n) ℂ) (hr : 0 ≤ r) :
    (empiricalSpectralMeasure A).real {0} * r ≤ ∫ z, tent r z ∂empiricalSpectralMeasure A := by
  have h : ({0} : Set ℂ).indicator (fun _ => r) ≤ tent r := by
    intro z
    by_cases hz : z ∈ ({0} : Set ℂ)
    · rw [Set.indicator_of_mem hz,Set.mem_singleton_iff.mp hz]
      simp [tent,hr]
    rw [Set.indicator_of_notMem hz]
    exact le_max_right _ _
  have he := integral_mono (empiricalSpectralMeasure_integrable A _) (empiricalSpectralMeasure_integrable A _) h
  rwa [integral_indicator_const _ (measurableSet_singleton _),smul_eq_mul] at he

theorem atom_gap (A : Matrix (Fin n) (Fin n) ℂ) (hr : 0 < r) (hr1 : r ≤ 1)
    (ha : 3*r ≤ (empiricalSpectralMeasure A).real {0}) :
    ENNReal.ofReal (r^2) < boundedLipschitzDistance (empiricalSpectralMeasure A) circularMeasure := by
  let f : BLTest := ⟨tent r,fun z => (tent_le hr.le z).trans hr1,tent_lipschitz r⟩
  unfold boundedLipschitzDistance
  refine lt_of_lt_of_le ?_ (le_iSup _ f)
  have he : r^2 < |(∫ z, tent r z ∂empiricalSpectralMeasure A) - ∫ z, tent r z ∂circularMeasure| := by
    apply lt_of_lt_of_le _ (le_abs_self _)
    linarith only [tent_atom A hr.le,tent_circular hr.le hr1,mul_le_mul_of_nonneg_right ha hr.le,
      sq_pos_of_pos hr]
  exact (ENNReal.ofReal_lt_ofReal_iff ((sq_pos_of_pos hr).trans he)).mpr he

end Divergent

end CircularLaw
