import CircularLaw.DenseTail
import CircularLaw.SquareSingularPerturbationBounds
import CircularLaw.PrefixDeterminantErrorGeometry
import CircularLaw.SpectralLogPotential

/-!
# Removing the common regularization at a single quantile
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

variable {n d : ℕ} {η c : ℝ}

theorem delta_scale (hc : 0 < c) (hη : 0 < η) {s : ℝ} (hs : 0 < s) :
    delta η (c⁻¹*s) = delta (c*η) s := by
  have he : η^2 + (c⁻¹*s)^2 = (c⁻¹)^2 * ((c*η)^2 + s^2) := by
    field_simp
  rw [delta, he, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) hs.ne', delta]
  push_cast
  ring

theorem gap_scale (A : Matrix (Fin n) (Fin n) ℂ) (hc : 0 < c)
    (hA : A.det ≠ 0) (hη : 0 < η) :
    gap ((c : ℂ)⁻¹ • A) η = gap A (c*η) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hB : ((c : ℂ)⁻¹ • A).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hc')) hA
  rw [gap_eq hB hη, gap_eq hA (mul_pos hc hη)]
  congr 1
  funext j
  rw [ordered_square_singular_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc.le]
  exact delta_scale hc hη (square_singular_values_pos_of_det_ne_zero A hA j)

theorem difference_bound {m : ℕ} (x : RowSliceMatrix n d) (z : ℂ)
    (hd : 0 < d) (hdn : d ≤ n) (hm : d ≤ m)
    (hc : 0 < c) (hc' : c ≤ Real.sqrt d)
    (hMin : ¬squareSmallestSingularFailure (fullShiftedSliceMatrix (z * (c : ℂ)) x)
      (terminalRadius n)) :
    |potential z (level m) c x / n - normalizedLogDeterminant (scaled c x) z| ≤
      ((m : ℝ)^(1/24 : ℝ))⁻¹ +
      meanLoss (fullShiftedSliceMatrix (z * (c : ℂ)) x) (bulk d) := by
  let A := fullShiftedSliceMatrix (z * (c : ℂ)) x
  have hN : 0 < n := by omega
  have ht := level_pos (show 0 < m by omega)
  have hA : A.det ≠ 0 := square_det_ne_zero_of_singular_lower_bound _ (terminal_pos n)
    (fun j => le_of_not_gt (fun hh => hMin ⟨j,hh.le⟩))
  have he : scaled c x - z • 1 = (c : ℂ)⁻¹ • A := by
    dsimp only [A, fullShiftedSliceMatrix, scaled]
    rw [smul_sub, mul_comm z, mul_smul, inv_smul_smul₀ (by exact_mod_cast hc.ne' : (c : ℂ) ≠ 0)]
  have he' : potential z (level m) c x / n - normalizedLogDeterminant (scaled c x) z =
      gap A (c * level m) := by
    rw [potential, normalizedLogDeterminant, ← sub_div, he]
    exact gap_scale A hc hA ht
  rw [he']
  obtain ⟨h1,h2⟩ := gap_bounds hN hA (mul_pos hc ht) (bulk_pos hd)
  rw [abs_of_nonneg h1]
  exact h2.trans (add_le_add (high_bulk hd hm hc') le_rfl)

end Dense

end CircularLaw
