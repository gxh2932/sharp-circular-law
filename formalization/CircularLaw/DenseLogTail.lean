import CircularLaw.DenseHalf

/-!
# Controlling determinant zeros explicitly at every fixed nonzero shift
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace Dense

open Divergent

variable {d : ℕ → ℕ} {z : ℂ}

def exception {n k : ℕ} (ε : ℝ) (z : ℂ) (x : RowSliceMatrix n k) : Prop :=
  (normalizedMatrix x - z • 1).det = 0 ∨
    ε < |normalizedLogDeterminant (normalizedMatrix x) z - circularLogPotential z|

def tail (d : ℕ → ℕ) (ε : ℝ) (z : ℂ) (n : ℕ) :=
  uniformProbability (exception ε z : RowSliceMatrix n (d n) → Prop)

theorem nonsingular {n k : ℕ} (x : RowSliceMatrix n k) (hk : 0 < k) (hkn : 2*k ≤ n)
    (h : ¬squareSmallestSingularFailure (fullShiftedSliceMatrix
      (z * (bulkRoot n k : ℂ)) x) (terminalRadius n)) :
    (normalizedMatrix x - z • 1).det ≠ 0 := by
  have hc : 0 < bulkRoot n k := Real.sqrt_pos.mpr (bulkScaleSq_pos hk (by omega))
  have hc' : (bulkRoot n k : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  let A := fullShiftedSliceMatrix (z * (bulkRoot n k : ℂ)) x
  have hA : A.det ≠ 0 := square_det_ne_zero_of_singular_lower_bound _ (terminal_pos n)
    (fun j => le_of_not_gt (fun hh => h ⟨j,hh.le⟩))
  have he : normalizedMatrix x - z • 1 = (bulkRoot n k : ℂ)⁻¹ • A := by
    dsimp only [A, fullShiftedSliceMatrix, normalizedMatrix]
    rw [smul_sub, mul_comm z, mul_smul, inv_smul_smul₀ hc']
    rfl
  rw [he, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hc')) hA

theorem half_tail (hd : Tendsto d atTop atTop) (hh : ∀ᶠ n in atTop, 2*d n ≤ n)
    (hz : z ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (tail d ε z) atTop (𝓝 0) := by
  have h0 := half_minimum_limit hd hh ((root_normalizer hd hh).shift hd hz)
  have hc := log_limit hd hh hz ε hε
  simp only [rowSliceMatrixLaw, finiteUniformMeasure_real] at hc
  have ht := h0.add hc
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _) ?_ ht
  filter_upwards [hd.eventually_gt_atTop 0, hh] with n h1 h2
  refine le_trans (uniformProbability_mono ?_) (uniformProbability_or_le _ _)
  rintro x (hx | hx)
  · exact Or.inl (by_contra fun h => nonsingular x h1 h2 h hx)
  · exact Or.inr hx

end Dense

end CircularLaw
