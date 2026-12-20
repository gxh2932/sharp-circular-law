import CircularLaw.DenseHybrid

/-!
# A one-row correction for common shifts in all columns
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {η : ℝ}

omit [Fintype n] [DecidableEq n] in
theorem gram_rescale (A : Matrix m m ℂ) (hη : 0 < η) :
    (A + (η^2) • (1 : Matrix m m ℂ)).det =
      ((η : ℂ)^2) ^ Fintype.card m * (1 + ((η : ℂ)^2)⁻¹ • A).det := by
  have hn : (η : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hη.ne')
  rw [← Matrix.det_smul, smul_add, smul_inv_smul₀ hn, add_comm]
  congr 2
  ext i j
  simp [Complex.real_smul]

theorem adjoint_gram (K : Matrix m n ℂ) (hη : 0 < η) :
    (hybridRowRidgeGram K η).det =
      ((η : ℂ)^2) ^ Fintype.card m * (1 + ((η : ℂ)^2)⁻¹ • (Kᴴ * K)).det := by
  rw [hybridRowRidgeGram, gram_rescale _ hη, ← Matrix.smul_mul,
      Matrix.det_one_add_mul_comm, Matrix.mul_smul]

theorem gram_eq (K L : Matrix m n ℂ) (hη : 0 < η) (h : Kᴴ * K = Lᴴ * L) :
    regularizedRowPotential K η = regularizedRowPotential L η := by
  rw [regularizedRowPotential, regularizedRowPotential, adjoint_gram K hη,
      adjoint_gram L hη, h]

theorem adjoint_eq (K : Matrix n n ℂ) (hη : 0 < η) :
    regularizedRowPotential Kᴴ η = regularizedRowPotential K η := by
  rw [regularizedRowPotential, regularizedRowPotential, adjoint_gram K hη,
      hybridRowRidgeGram, Matrix.conjTranspose_conjTranspose, gram_rescale _ hη]

def increment (K : Matrix m n ℂ) (v : EuclideanSpace ℂ n) (η : ℝ) :=
  Real.sqrt (η^2 + matrixEuclideanQuadratic (hybridConjugateComparisonMatrix K η) v)

theorem increment_bounds (K : Matrix m n ℂ) (hη : 0 < η) (v : EuclideanSpace ℂ n) :
    η ≤ increment K v η ∧ increment K v η ≤ η + ‖v‖ := by
  have hp := hybridConjugateComparisonMatrix_positive_contraction K hη
  have hq := matrixEuclideanQuadratic_nonneg hp.1 v
  unfold increment
  constructor
  · exact (Real.sqrt_sq hη.le).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right hq))
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [positiveContraction_quadratic_le_norm_sq hp v, mul_nonneg hη.le (norm_nonneg v)]

theorem appended_error (A B : Matrix n n ℂ) (hη : 0 < η) (v w : EuclideanSpace ℂ n)
    (he : (hybridInsertedRows Aᴴ v)ᴴ * hybridInsertedRows Aᴴ v =
      (hybridInsertedRows Bᴴ w)ᴴ * hybridInsertedRows Bᴴ w)
    {R : ℝ} (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) :
    |regularizedRowPotential A η - regularizedRowPotential B η| ≤ Real.log ((η+R)/η) := by
  have hh := gram_eq _ _ hη he
  rw [regularizedRowPotential_inserted _ hη, regularizedRowPotential_inserted _ hη,
    adjoint_eq A hη, adjoint_eq B hη] at hh
  have ha := increment_bounds Aᴴ hη v
  have hb := increment_bounds Bᴴ hη w
  have hr : regularizedRowPotential A η - regularizedRowPotential B η =
      Real.log (increment Bᴴ w η) - Real.log (increment Aᴴ v η) := by
    unfold increment
    linarith
  rw [hr]
  exact abs_log_sub_log_le_range hη hb.1 ha.1
    (hb.2.trans (add_le_add le_rfl hw)) (ha.2.trans (add_le_add le_rfl hv))

end Dense

end CircularLaw
