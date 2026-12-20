import CircularLaw.DivCapture

/-!
# The reference subspace and its singular-value approximation bound
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix InnerProductSpace

variable {s k r : ℕ}

theorem subsum {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ↪ κ) (f : ι → ℝ) (g : κ → ℝ)
    (h : ∀ i, f i ≤ g (e i)) (hg : ∀ i, 0 ≤ g i) : (∑ i, f i) ≤ ∑ i, g i := by
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hg i)

def referencePlane (B : Matrix (Fin s) (Fin s) ℂ) (k : ℕ) :=
  LinearMap.ker (leadingRowCompression B (Nat.sub_le s k)).toEuclideanLin

theorem reference_dim (B : Matrix (Fin s) (Fin s) ℂ) (k : ℕ) :
    Module.finrank ℂ (referencePlane B k) ≤ k := by
  unfold referencePlane
  rw [full_row_gram_kernel_dimension _ (by rw [leading_row_compression_coisometry]; simp),
    Fintype.card_fin, Fintype.card_fin]
  omega

theorem head_control (B : Matrix (Fin s) (Fin s) ℂ) {t : ℝ} (ht : 0 < t)
    (hb : Above B k t) (v : EuclideanSpace ℂ (Fin s)) :
    t * ‖(leadingRowCompression B (Nat.sub_le s k)).toEuclideanLin v‖ ≤ ‖Bᴴ.toEuclideanLin v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  let h := Nat.sub_le s k
  let e : Fin (s-k) ↪ Fin (Fintype.card (Fin s)) :=
    ⟨leadingSingularIndex h,fun i j hij => Fin.ext (congrArg (@Fin.val (Fintype.card (Fin s))) hij)⟩
  let H := Matrix.isHermitian_mul_conjTranspose_self B
  let T := Matrix.isHermitian_iff_isSymmetric.mp H
  have he := symmetric_quadratic_spectral_sum T finrank_euclideanSpace v
  rw [matrix_row_gram_quadratic_eq_adjoint_norm] at he
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum,he]
  change (∑ j : Fin (s-k), _) ≤ ∑ i, H.eigenvalues₀ i *
    ‖(T.eigenvectorBasis finrank_euclideanSpace).repr v i‖ ^ 2
  refine subsum e _ _ ?_ (fun i => mul_nonneg (ordered_matrix_gram_eigenvalues_nonneg B i) (sq_nonneg _))
  intro j
  rw [leading_row_compression_coordinates, ← ordered_matrix_singular_values_sq]
  have hh := hb j j.isLt
  rw [sv_near B (lt_of_lt_of_le j.isLt h)] at hh
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hh _) (sq_nonneg _)

theorem isometry_lift (C : Matrix (Fin r) (Fin s) ℂ) (hc : C*Cᴴ = 1)
    (u : EuclideanSpace ℂ (Fin r)) :
    C.toEuclideanLin (Cᴴ.toEuclideanLin u) = u ∧ ‖Cᴴ.toEuclideanLin u‖ = ‖u‖ := by
  constructor
  · change ((C.toLpLin 2 2) ∘ₗ (Cᴴ.toLpLin 2 2)) u = _
    rw [← Matrix.toLpLin_mul_same,hc,Matrix.toLpLin_one,LinearMap.id_apply]
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← matrix_row_gram_quadratic_eq_adjoint_norm,hc,Matrix.toEuclideanLin,Matrix.toLpLin_one,
      LinearMap.id_apply,InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    rfl

theorem reference_close (B : Matrix (Fin s) (Fin s) ℂ) {t : ℝ} (ht : 0 < t)
    (hb : Above B k t) (v : EuclideanSpace ℂ (Fin s)) :
    ∃ y ∈ referencePlane B k, t * ‖v-y‖ ≤ ‖Bᴴ.toEuclideanLin v‖ := by
  let C := leadingRowCompression B (Nat.sub_le s k)
  let u := C.toEuclideanLin v
  obtain ⟨hu,he⟩ := isometry_lift C (leading_row_compression_coisometry _ _) u
  refine ⟨v - Cᴴ.toEuclideanLin u, LinearMap.mem_ker.mpr ?_, ?_⟩
  · change C.toEuclideanLin _ = 0
    rw [map_sub,hu,sub_self]
  rw [sub_sub_cancel,he]
  exact head_control B ht hb v

end Divergent

end CircularLaw
