import CircularLaw.DenseLogLimit

/-!
# The whole interval up to half density
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

open scoped ENNReal

theorem normalized_energy {n d : ℕ} (rows : RowSliceMatrix n d)
    (hd : 0 < d) (hh : 2*d ≤ n) :
    squareMatrixEnergy (normalizedMatrix rows) / n ≤ 2 := by
  have hn : 0 < n := by omega
  have hv := bulkScaleSq_pos hd (by omega : d < n)
  have hfr : squareMatrixEnergy (sliceMatrix rows) = (n : ℝ)*d := frobenius_sq rows
  rw [normalizedMatrix, squareMatrixEnergy_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hv.le, hfr,
    div_le_iff₀ (by positivity), inv_mul_le_iff₀ hv]
  have hl : (d : ℝ) ≤ 2 * bulkScaleSq n d := by
    unfold bulkScaleSq
    nlinarith [mul_le_mul_of_nonneg_left (half_fraction hd hh) (Nat.cast_nonneg (α := ℝ) d)]
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]

theorem energy_bounded {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hh : ∀ᶠ n in atTop, 2*d n ≤ n) :
    VaryingBoundedInProbability (fun n => rowSliceMatrixLaw n (d n))
      (fun n rows => squareMatrixEnergy (normalizedMatrix rows) / n) := by
  intro δ hδ
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [hh, hd.eventually_gt_atTop 0] with n hh hp
  have hEmpty : {rows : RowSliceMatrix n (d n) |
      (2 : ℝ) < |squareMatrixEnergy (normalizedMatrix rows) / n|} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro rows hRows
    have hNonneg := div_nonneg (squareMatrixEnergy_nonneg (normalizedMatrix rows))
      (Nat.cast_nonneg n)
    simp only [Set.mem_setOf_eq, abs_of_nonneg hNonneg] at hRows
    exact (normalized_energy rows hp hh).not_gt hRows
  rw [hEmpty, measureReal_empty]
  exact hδ

theorem half_law (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hh : ∀ᶠ n in atTop, 2*d n ≤ n) : CircularConvergence d := by
  let d' := fun n => min (d n) n
  haveI : ∀ n, IsProbabilityMeasure (rowSliceMatrixLaw n (d' n)) := fun n =>
    rowSliceMatrixLaw_probability (Nat.min_le_right (d n) n)
  have hd' : Tendsto d' atTop atTop := by
    apply hd.congr'
    filter_upwards [hh] with n hn
    exact (Nat.min_eq_left (by omega : d n ≤ n)).symm
  have hh' : ∀ᶠ n in atTop, 2*d' n ≤ n := by
    filter_upwards [hh] with n hn
    unfold d'
    omega
  have hLog : ∀ᵐ z : ℂ ∂volume, VaryingConvergesInProbability
      (fun n => rowSliceMatrixLaw n (d' n))
      (fun _ rows => normalizedLogDeterminant (normalizedMatrix rows) z) (circularLogPotential z) := by
    filter_upwards [Measure.ae_ne (volume : Measure ℂ) 0] with z hz
    exact log_limit hd' hh' hz
  have hCircular := matrix_circular_hermitization
    (fun n => rowSliceMatrixLaw n (d' n)) (fun _ rows => normalizedMatrix rows)
    (fun _ => measurable_of_countable _) (energy_bounded hd' hh') hLog
  intro ε hε
  apply (hCircular ε hε).congr'
  filter_upwards [hh] with n hn
  dsimp only [d']
  rw [Nat.min_eq_left (by omega : d n ≤ n)]
  exact finiteUniformMeasure_real (fun rows : RowSliceMatrix n (d n) => ENNReal.ofReal ε <
    boundedLipschitzDistance (empiricalSpectralMeasure (normalizedMatrix rows)) circularMeasure)

end Dense

end CircularLaw
