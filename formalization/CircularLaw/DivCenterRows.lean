import CircularLaw.DivVisibleDegrees

/-!
# A near-constant vector cannot have small image on many long rows
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {M B N d : ℕ}

def touched (a : Fin B ↪ Fin N) (x : Fin M → RowSlice N d) (S : Finset (Fin B)) :=
  S.biUnion (fun j => matrixColumnSupport (visible a x) j)

theorem touched_bound (a : Fin B ↪ Fin N) (x : Fin M → RowSlice N d) (S : Finset (Fin B))
    (hCol : MatrixColumnDegreeBudget (visible a x) 8 N d)
    (hs : 128 * d * S.card ≤ N) (hl : Real.log ((N : ℝ) / S.card) ≤ d) :
    8 * (touched a x S).card ≤ N := by
  have hh : ((touched a x S).card : ℝ) ≤
      ∑ j ∈ S, ((matrixColumnSupport (visible a x) j).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr Finset.card_biUnion_le
  have hsR : 128 * (d : ℝ) * S.card ≤ N := by exact_mod_cast hs
  have h : 8 * ((touched a x S).card : ℝ) ≤ N := by
    nlinarith [hh.trans (hCol S), Nat.cast_nonneg (α := ℝ) S.card]
  exact_mod_cast h

theorem untouched (a : Fin B ↪ Fin N) (x : Fin M → RowSlice N d) (S : Finset (Fin B))
    {i : Fin M} (hi : i ∉ touched a x S) (j : Fin B) (hj : j ∈ visibleSupport a (x i)) :
    j ∉ S := by
  intro hjS
  have hm : a j ∈ (x i).val := (Finset.mem_filter.mp hj).2
  apply hi
  exact Finset.mem_biUnion.mpr ⟨j, hjS, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simp [visible, rowEntry, hm]⟩⟩

theorem center_image_lower (I : Finset (Fin B)) (j : Fin B) (v : EuclideanSpace ℂ (Fin B))
    (z w : ℂ) {u : ℝ} (hu : 0 < u)
    (hI : (1 : ℝ) ≤ I.card) (hz : 8 * ‖z‖ ≤ I.card) (hw : 36*u ≤ ‖w‖)
    (hj : ‖v j - w‖ ≤ 9*u) (h : ∀ l ∈ I, ‖v l - w‖ ≤ 9*u) :
    u ≤ ‖(∑ l ∈ I, v l) - z * v j‖ := by
  have hsum : ‖∑ l ∈ I, (v l - w)‖ ≤ (I.card : ℝ) * (9*u) := by
    apply (norm_sum_le _ _).trans
    exact (Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have htri := norm_sub_le_norm_sub_add_norm_sub ((I.card : ℂ) * w) (∑ l ∈ I, v l) (z * v j)
  rw [norm_sub_rev _ (∑ l ∈ I, v l)] at htri
  have htotal := norm_sub_le_norm_sub_add_norm_sub ((I.card : ℂ) * w) (z * v j) 0
  simp only [sub_zero, norm_mul, Complex.norm_natCast] at htotal
  have hv := norm_sub_le_norm_sub_add_norm_sub (v j) w 0
  simp only [sub_zero] at hv
  have h1 := mul_le_mul_of_nonneg_left (show ‖v j‖ ≤ 9*u + ‖w‖ by linarith) (norm_nonneg z)
  have h2 := mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ 9*u + ‖w‖)
  have h3 := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) I.card)
  have h4 := mul_le_mul_of_nonneg_right hI hu.le
  linarith

end Divergent

end CircularLaw
