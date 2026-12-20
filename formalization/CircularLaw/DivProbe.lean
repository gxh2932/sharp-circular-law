import CircularLaw.DivSoftInsertion

/-!
# One subspace test for every admissible retained rank
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix InnerProductSpace

variable {n m r j : ℕ}

def tailSpace (A : Matrix (Fin n) (Fin m) ℂ) (hr : r ≤ n) :=
  LinearMap.ker (leadingCompressedRows A hr).toEuclideanLin

theorem tailSpace_dim (A : Matrix (Fin n) (Fin m) ℂ) (hr : r ≤ n) :
    m - r ≤ Module.finrank ℂ (tailSpace A hr) := by
  let T := (leadingCompressedRows A hr).toEuclideanLin
  have h := T.finrank_range_add_finrank_ker
  have ha := (LinearMap.range T).finrank_le
  simp only [finrank_euclideanSpace, Fintype.card_fin] at h ha
  change m - r ≤ Module.finrank ℂ (LinearMap.ker T)
  omega

theorem tailSpace_anti (A : Matrix (Fin n) (Fin m) ℂ) (hr : r ≤ n) (hj : j ≤ n)
    (h : r ≤ j) : tailSpace A hj ≤ tailSpace A hr := by
  intro v hv
  rw [tailSpace, LinearMap.mem_ker] at hv ⊢
  ext i
  have hh := congrArg (fun w : EuclideanSpace ℂ (Fin j) => w ⟨i, i.isLt.trans_le h⟩) hv
  exact hh

theorem projection_mono {U V : Submodule ℂ (EuclideanSpace ℂ (Fin m))} (h : U ≤ V)
    (x : EuclideanSpace ℂ (Fin m)) : ‖U.starProjection x‖ ≤ ‖V.starProjection x‖ := by
  rw [← Submodule.starProjection_comp_starProjection_of_le h]
  exact U.norm_starProjection_apply_le _

def probeFailure (A : Matrix (Fin n) (Fin m) ℂ) (u : ℕ) (γ : ℝ)
    (x : EuclideanSpace ℂ (Fin m)) :=
  sv A (n-u) < γ ∧ ‖(tailSpace A (Nat.sub_le n u)).starProjection x‖ < γ

theorem probe_alternative {A : Matrix (Fin n) (Fin m) ℂ} {u : ℕ} {γ : ℝ}
    {x : EuclideanSpace ℂ (Fin m)} (hr : r ≤ n) (hu : r + u ≤ n)
    (h : ¬probeFailure A u γ x) :
    γ ≤ sv A r ∨ γ ≤ ‖(tailSpace A hr).starProjection x‖ := by
  by_cases ha : γ ≤ sv A r
  · exact Or.inl ha
  right
  have he : sv A (n-u) < γ := (sv_antitone A (show r ≤ n-u by omega)).trans_lt
    (lt_of_not_ge ha)
  exact (le_of_not_gt (fun hp => h ⟨he, hp⟩)).trans
    (projection_mono (tailSpace_anti A hr (Nat.sub_le n u) (by omega)) x)

theorem probe_product {B : Matrix (Fin (n+1)) (Fin m) ℂ} {u : ℕ} {γ : ℝ}
    (hu : 0 < u) (hr : r + u ≤ n)
    (h : ¬probeFailure (B.submatrix Fin.castSucc id) u γ (rowAdjointVector (lastRowVector B))) :
    γ * leadingRowSingularProduct (B.submatrix Fin.castSucc id) (show r ≤ n by omega) ≤
      leadingRowSingularProduct B (show r+1 ≤ n+1 by omega) := by
  have h0 : r ≤ n := by omega
  have h1 : r+1 ≤ n := by omega
  rcases probe_alternative h0 hr h with hn|hp
  · refine le_trans ?_ (last_row_same_prefix_product_le B h1 _)
    rw [leading_row_singular_product_succ _ h0 h1, mul_comm γ]
    exact mul_le_mul_of_nonneg_left (hn.trans_eq (sv_near _ h1)) (leading_row_singular_product_nonneg _ _)
  · rw [last_row_leading_singular_product B h0]
    exact row_addition_product_bound_of_projection _ _ _ hp

end Divergent

end CircularLaw
