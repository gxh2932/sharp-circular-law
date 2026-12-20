import CircularLaw.DivRankRates
import CircularLaw.GaussianIntermediateSingularBounds
import CircularLaw.BernoulliProjectionSmallBall

/-!
# Encoding a visible subspace projection as a full-population contraction
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix InnerProductSpace ComplexOrder
variable {N M h : ℕ}

def restrictVector (f : Fin M ↪ Fin N) (v : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 fun i => v (f i)

def selectRows (f : Fin M ↪ Fin N) : Matrix (Fin M) (Fin N) ℂ := matrixRowRestriction 1 f

theorem selectRows_gram (f : Fin M ↪ Fin N) :
    selectRows f * (selectRows f)ᴴ = 1 := by
  rw [selectRows, matrixRowRestriction_gram, Matrix.conjTranspose_one, Matrix.one_mul]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.one_apply, f.injective.eq_iff]

theorem selectRows_apply (f : Fin M ↪ Fin N) (v : EuclideanSpace ℂ (Fin N)) :
    (selectRows f).toEuclideanLin v = restrictVector f v := by
  ext i
  change (1 : Matrix (Fin N) (Fin N) ℂ).mulVec v.ofLp (f i) = v (f i)
  rw [Matrix.one_mulVec]

variable {V : Submodule ℂ (EuclideanSpace ℂ (Fin M))}

def basisRows (B : OrthonormalBasis (Fin h) ℂ V) : Matrix (Fin h) (Fin M) ℂ :=
  fun i j => star ((B i : EuclideanSpace ℂ (Fin M)) j)

theorem basisRows_gram (B : OrthonormalBasis (Fin h) ℂ V) :
    basisRows B * (basisRows B)ᴴ = 1 := by
  ext i j
  rw [Matrix.one_apply]
  have he := (orthonormal_iff_ite.mp B.orthonormal) i j
  change ⟪(B i : EuclideanSpace ℂ (Fin M)), (B j : EuclideanSpace ℂ (Fin M))⟫_ℂ = _ at he
  simpa only [Matrix.mul_apply, basisRows, Matrix.conjTranspose_apply, star_star,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, mul_comm] using he

theorem basisRows_norm (B : OrthonormalBasis (Fin h) ℂ V) (v : EuclideanSpace ℂ (Fin M)) :
    ‖(basisRows B).toEuclideanLin v‖ ^ 2 = ‖V.starProjection v‖ ^ 2 := by
  rw [orthogonal_projection_basis_energy V B, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

theorem projection_contraction (Q : Matrix (Fin h) (Fin N) ℂ) (hQ : Q * Qᴴ = 1) :
    IsPositiveMatrixContraction (Qᴴ * Q) ∧ (Qᴴ * Q).trace.re = h := by
  have he : (Qᴴ * Q) * (Qᴴ * Q) = Qᴴ * Q := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ Q, hQ, Matrix.mul_one]
  constructor
  · refine ⟨Matrix.posSemidef_conjTranspose_mul_self Q, ?_⟩
    have hp := Matrix.posSemidef_conjTranspose_mul_self (1 - Qᴴ * Q)
    rwa [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, sub_mul, mul_sub, Matrix.one_mul, Matrix.one_mul,
      mul_sub, Matrix.mul_one, he, sub_self, sub_zero] at hp
  · rw [Matrix.trace_mul_comm, hQ]
    simp

theorem visible_contraction (f : Fin M ↪ Fin N) (V : Submodule ℂ (EuclideanSpace ℂ (Fin M))) :
    ∃ P : Matrix (Fin N) (Fin N) ℂ, IsPositiveMatrixContraction P ∧
      P.trace.re = Module.finrank ℂ V ∧
      ∀ v, matrixEuclideanQuadratic P v = ‖V.starProjection (restrictVector f v)‖^2 := by
  let B := stdOrthonormalBasis ℂ V
  let Q := basisRows B * selectRows f
  have hQ : Q * Qᴴ = 1 := by
    rw [show Q = _ from rfl, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc (basisRows B), selectRows_gram, Matrix.mul_one, basisRows_gram]
  obtain ⟨hp,ht⟩ := projection_contraction _ hQ
  refine ⟨_,hp,ht, fun v => ?_⟩
  have he := matrix_row_gram_quadratic_eq_adjoint_norm Qᴴ v
  rw [Matrix.conjTranspose_conjTranspose] at he
  rw [matrixEuclideanQuadratic, he]
  change ‖(basisRows B * selectRows f).toEuclideanLin v‖^2 = _
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  change ‖(basisRows B).toEuclideanLin ((selectRows f).toEuclideanLin v)‖^2 = _
  rw [selectRows_apply, basisRows_norm]

end Divergent

end CircularLaw
