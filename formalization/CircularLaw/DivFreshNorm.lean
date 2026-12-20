import CircularLaw.DivFreshProbe
import CircularLaw.FiniteUniformEmbeddingRestriction

/-!
# Deterministic norm bound for the appended row
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix InnerProductSpace

variable {n N s d k m : ℕ} {z : ℂ}

theorem visible_energy (f : Fin m ↪ Fin N) (x : RowSlice N d) :
    (∑ i, ‖rowEntry x (f i)‖ ^ 2) ≤ (d:ℝ) := by
  let T := Finset.univ.filter (fun i => f i ∈ x.val)
  have hsub : T.map f ⊆ x.val := by
    rintro _ hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact (Finset.mem_filter.mp hi).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_map, x.property] at hc
  have he : (T.card:ℝ) = ∑ i, ‖rowEntry x (f i)‖ ^ 2 := by
    simp only [T, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : f i ∈ x.val <;> simp [rowEntry, hi]
  rw [← he]
  exact_mod_cast hc

theorem visible_norm (f : Fin m ↪ Fin N) (x : RowSlice N d) (hd : 1 ≤ d) :
    ‖restrictVector f (rowSliceEuclideanRow x)‖ ≤ (d:ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  exact (visible_energy f x).trans (by nlinarith [show (1:ℝ) ≤ d by exact_mod_cast hd])

theorem last_row (f : Fin (s+1) ↪ Fin N) (x : Fin (s+1) → RowSlice N d) (z : ℂ) :
    lastRowVector (sample f z x) =
      restrictVector f (rowSliceEuclideanRow (x (Fin.last s))) +
        EuclideanSpace.single (Fin.last s) (-z) := by
  ext j
  by_cases h : Fin.last s = j <;>
    simp [lastRowVector, sample_apply, restrictVector, rowSliceEuclideanRow,
      EuclideanSpace.single_apply,h,Ne.symm,sub_eq_add_neg]

namespace Stage

theorem degree_visible (h : Stage n N s d k z) : 2*d ≤ N := by
  have := h.hidden
  have := h.sparse
  have := h.reserve_lower
  omega

theorem cap_large (h : Stage n N s d k z) : 3*(d:ℝ) ≤ cap d := by
  have hd : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by have := h.enough; omega)
  have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hd 2
  unfold cap
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem row_cap (h : Stage n N s d k z) (f : Fin (s+1) ↪ Fin N)
    (x : Fin (s+1) → RowSlice N d) :
    floorRidge n d k + ‖lastRowVector (sample f z x)‖ ≤ cap d := by
  rw [last_row]
  refine le_trans (add_le_add h.toScale.floor_le_degree (norm_add_le _ _)) (le_trans ?_ h.cap_large)
  rw [EuclideanSpace.norm_single, norm_neg]
  linarith only [h.shiftTop, norm_nonneg z,
    visible_norm f (x (Fin.last s)) (by have := h.enough; omega)]

end Stage

end Divergent

end CircularLaw
