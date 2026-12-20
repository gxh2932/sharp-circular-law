import CircularLaw.LossEnergy

/-!
# Uniform mean singular value for every density
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace LogLoss

open Divergent Dense

variable {n d : ℕ}

theorem small_energy (x : RowSliceMatrix n d) (hp : 0 < d) (hd : 2*d ≤ n) (z : ℂ) :
    squareMatrixEnergy (normalizedMatrix x - z • 1) ≤ scale z * n := by
  have hn : 0 < n := by omega
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mp (normalized_energy x hp hd)
  unfold scale
  linarith [squareMatrixEnergy_shift_le (normalizedMatrix x) z]

theorem large_energy (x : RowSliceMatrix n d) (hd : 2 ≤ d) (ht : d+2 ≤ n) (z : ℂ) :
    squareMatrixEnergy (normalizedMatrix x - z • 1) ≤ scale z * (n : ℝ)^2 := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hv := valid_scale hd ht
  have he : squareMatrixEnergy (normalizedMatrix x) ≤ (n : ℝ)^2 := by
    have hfr : squareMatrixEnergy (sliceMatrix x) = (n : ℝ)*d := frobenius_sq x
    rw [normalizedMatrix, squareMatrixEnergy_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by linarith),hfr]
    refine (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hv)).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by positivity)
  have h2 : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  refine (squareMatrixEnergy_shift_le _ _).trans ?_
  unfold scale
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖z‖)]

theorem full_moment (x : RowSliceMatrix n d) (hd : 2 ≤ d) (ht : d+2 ≤ n) (z : ℂ) :
    finiteMean (orderedSquareSingularValues (normalizedMatrix x - z • 1)) ≤ budget z := by
  have hn : 0 < n := by omega
  have hv : d ≤ n := by omega
  have he := large_energy x hd ht z
  by_cases hh : 2*d ≤ n
  · refine moment_bound _ (normalizedMatrix x - z • 1) 0 ?_ hn
      (scale_one z) he (small_energy x (by omega) hh z)
    ext i j
    simp [constantEntryMatrix]
  let V := normalizedMatrix (complement hv x) - (-z) • 1
  let c := (Real.sqrt (bulkScaleSq n d) : ℂ)⁻¹
  refine moment_bound _ (-V) c ?_ hn (scale_one z) he ?_
  · ext i j
    simp only [V,normalizedMatrix,complement_scale hv hn, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.add_apply,Matrix.sub_apply,smul_eq_mul, complement_entries,constantEntryMatrix,c]
    ring
  · have hV := small_energy (complement hv x) (by omega) (by omega) (-z)
    simpa only [squareMatrixEnergy,V,Matrix.neg_apply,norm_neg,scale] using hV

end LogLoss

end CircularLaw
