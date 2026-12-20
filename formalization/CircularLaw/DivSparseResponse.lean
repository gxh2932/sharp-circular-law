import CircularLaw.DivPredictionResidual
import CircularLaw.DivGrowth

/-!
# Approximating an output on a fixed exceptional set
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {ι ρ : Type*} [Fintype ι]

abbrev Params (T : Finset ι) := ℂ × (T → ℂ)

def embedParam (T : Finset ι) (j : ι) : Params T →ₗ[ℝ] ℂ where
  toFun v := if hj : j ∈ T then v.2 ⟨j,hj⟩ else v.1
  map_add' x y := by by_cases hj : j ∈ T <;> simp [hj]
  map_smul' c x := by by_cases hj : j ∈ T <;> simp [hj]

def response (A : Matrix ρ ι ℂ) (T : Finset ι) (i : ρ) : Params T →ₗ[ℝ] ℂ :=
  ∑ j, A i j • embedParam T j

theorem response_apply (A : Matrix ρ ι ℂ) (T : Finset ι) (i : ρ) (v : Params T) :
    response A T i v = ∑ j, A i j * embedParam T j v := by
  simp [response, LinearMap.sum_apply]

omit [Fintype ι] in
theorem params_rank (T : Finset ι) : Module.finrank ℝ (Params T) = 2 + 2 * T.card := by
  simp [Params, Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]

theorem param_bound (A : Matrix ρ ι ℂ) (T : Finset ι) (i : ρ)
    (v : EuclideanSpace ℂ ι) (w : ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ j ∉ T, ‖v j - w‖ ≤ δ) :
    ‖A.toEuclideanLin v i - response A T i (w, fun j => v j)‖ ≤ matrixRowL1Mass A i * δ := by
  rw [response_apply, matrixRowL1Mass, Finset.sum_mul]
  change ‖(∑ j, A i j * v j) - _‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases hj : j ∈ T
  · simpa [embedParam, hj] using hδ
  · simpa [embedParam, hj] using h j hj

theorem shifted_entry (A : Matrix ρ ι ℂ) (e : ρ ↪ ι) (z : ℂ)
    (v : EuclideanSpace ℂ ι) (i : ρ) :
    (diagonalEmbeddedShift A e z).toEuclideanLin v i = A.toEuclideanLin v i - z * v (e i) := by
  classical
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, diagonalEmbeddedShift,
    sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  simp

theorem shifted_mass (A : Matrix ρ ι ℂ) (e : ρ ↪ ι) (z : ℂ) (i : ρ) :
    matrixRowL1Mass (diagonalEmbeddedShift A e z) i ≤ matrixRowL1Mass A i + ‖z‖ := by
  classical
  unfold matrixRowL1Mass diagonalEmbeddedShift
  apply (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => norm_sub_le (A i j) (if e i = j then z else 0))).trans
  rw [Finset.sum_add_distrib]
  simp [apply_ite norm]

end Divergent

end CircularLaw
