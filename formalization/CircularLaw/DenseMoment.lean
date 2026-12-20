import CircularLaw.DistanceLogDegreeMoment
import CircularLaw.RegularizedDistanceFourthMoment
import CircularLaw.LogComparisonGeometry
import CircularLaw.MeasureModel

/-!
# Absolute deviation of a single regularized log distance from its RMS comparator
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open scoped Matrix InnerProductSpace

open scoped NNReal

theorem deficit {D X : ℝ} (hD : 0 ≤ D) (hX : 0 ≤ X) :
    2 * D^2 * (D-X) ≤ 4 * D^2 + (X^2-D^2)^2 := by
  rcases le_total X D with h | h
  · nlinarith [sq_nonneg (X^2-D^2+D), mul_nonneg hD (mul_nonneg hX (sub_nonneg.mpr h))]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))
      (by positivity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem distance_deficit {P : Matrix ι ι ℂ} (hP : IsPositiveMatrixContraction P)
    (p : ℝ≥0) (hp : p ≤ 1) (η : ℝ) (u : EuclideanSpace ℂ ι) :
    |regularizedDistanceMean P η u p hp - regularizedDistanceScale P η u p| ≤ 6 := by
  let D := regularizedDistanceScale P η u p
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  rw [abs_of_nonpos (sub_nonpos.mpr (regularizedDistanceMean_le_scale hP.1 p hp η u)),
    neg_sub]
  rcases hD.eq_or_lt with h | h
  · change D - _ ≤ _
    linarith [regularizedDistanceMean_nonneg P p hp η u]
  have hs : D^2 = regularizedDistanceScaleSq P η u p :=
    regularizedDistanceScale_sq hP.1 p hp η u
  have hpt (x : ι → Bool) := deficit hD (regularizedDistance_nonneg P η u (bernoulliCubeVector x))
  have hi := integral_mono (μ := bernoulliCubeLaw ι p hp)
    Integrable.of_finite Integrable.of_finite hpt
  rw [integral_const_mul, integral_sub Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const, integral_const,
    probReal_univ, one_smul, one_smul] at hi
  have hv := regularizedDistance_squared_fluctuation_second_moment_le hP p hp η u
  rw [← hs] at hv
  change 2 * D ^ 2 * (D - regularizedDistanceMean P η u p hp) ≤ _ at hi
  apply le_of_mul_le_mul_left _ (show 0 < 2 * D^2 by positivity)
  change 2 * D^2 * (D - _) ≤ _
  linarith

theorem log_rms {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsPositiveMatrixContraction P)
    {η : ℝ} (hη : 0 < η) (u : EuclideanSpace ℂ (Fin n)) :
    finiteMean (fun s : RowSlice n d => |Real.log (regularizedDistance P η u
      (rowSliceEuclideanRow s)) - Real.log (regularizedDistanceScale P η u
        (rowBernoulliParameter n d))|) ≤ (288 * Real.sqrt (rowLogDegree d) + 6) / η := by
  letI : Nonempty (RowSlice n d) := rowSlice_nonempty hdn
  let p := rowBernoulliParameter n d
  have hp : p ≤ 1 := rowBernoulliParameter_le_one (by omega) hdn
  let μ := regularizedDistanceMean P η u p hp
  let D := regularizedDistanceScale P η u p
  have hD : η ≤ D := (regularizedDistanceMean_ge_eta hP.1 p hp η u).trans
    (regularizedDistanceMean_le_scale hP.1 p hp η u)
  have hm := regularizedDistance_slice_absolute_moment hd hdn hP η u
  rw [rowSliceLaw, integral_finiteUniformMeasure] at hm
  have hpt (s : RowSlice n d) :
      |Real.log (regularizedDistance P η u (rowSliceEuclideanRow s)) - Real.log D| ≤
      (|regularizedDistance P η u (rowSliceEuclideanRow s) - μ| + 6) * η⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (abs_log_sub_log_le_distance_div_lower hη (regularizedDistance_ge_eta hP.1 η u _)
      hD).trans (div_le_div_of_nonneg_right ((abs_sub_le _ μ _).trans
        (add_le_add le_rfl (distance_deficit hP p hp η u))) hη.le)
  refine (finiteMean_mono hpt).trans ?_
  rw [finiteMean_mul_const, finiteMean_add, finiteMean_const, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (add_le_add hm le_rfl) hη.le

end Dense

end CircularLaw
