import CircularLaw.DivEligiblePairs

/-!
# The two orientations of a pair with one incidence
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

namespace Pairing

variable {M N d : ℕ} (P : Pairing M)

theorem single_pair_entry (a : Fin M ↪ Fin N) (x : Fin M → RowSlice N d)
    (S : Finset (Fin M)) {j : Fin M} (hj : j ∈ P.uniquePairs a x S) :
    ∃ i ∈ S, ‖visible a x i j - visible a x i (P.p j)‖ = 1 ∧
      ∀ k ∈ S, k ≠ i → visible a x k j = visible a x k (P.p j) := by
  obtain ⟨hl, hs⟩ := Finset.mem_filter.mp hj
  obtain ⟨⟨i,l⟩, hmem, hb, huniq⟩ := (singles_iff _ _ _).mp hs
  obtain ⟨hi, hli⟩ := Finset.mem_sigma.mp hmem
  change l ∈ (x i).val at hli
  have h (k : Fin M) (hk : k ∈ S) (t : Fin N) (ht : P.box a t = a j)
      (hm : t ∈ (x k).val) : k = i ∧ t = l := by
    have he := huniq ⟨k,t⟩ (Finset.mem_sigma.mpr ⟨hk,hm⟩) ht
    exact ⟨congrArg Sigma.fst he, congrArg (fun u => u.2) he⟩
  have hleft := (P.box_eq a hl _).mpr (Or.inl (rfl : a j = a j))
  have hright := (P.box_eq a hl _).mpr (Or.inr (rfl : a (P.p j) = a (P.p j)))
  have hne : a (P.p j) ≠ a j := fun he =>
    Finset.disjoint_left.mp P.disj hl (a.injective he ▸ P.left _ hl)
  refine ⟨i, hi, ?_, ?_⟩
  · rcases (P.box_eq a hl l).mp hb with he | he
    · have hn : a (P.p j) ∉ (x i).val := fun hm => hne ((h i hi _ hright hm).2.trans he)
      rw [he] at hli
      simp [visible, rowEntry, hli, hn]
    · have hn : a j ∉ (x i).val := fun hm => hne ((h i hi _ hleft hm).2.trans he).symm
      rw [he] at hli
      simp [visible, rowEntry, hli, hn]
  · intro k hk hki
    have hn : a j ∉ (x k).val := fun hm => hki (h k hk _ hleft hm).1
    have hn' : a (P.p j) ∉ (x k).val := fun hm => hki (h k hk _ hright hm).1
    simp [visible, rowEntry, hn, hn']

def byPairs (S : Finset (Fin M)) (ω : Fin M → Bool) (i : Fin M) : Equiv.Perm (Fin M) :=
  if i ∈ S then P.toggle ω else Equiv.refl _

theorem paired_difference (a : Fin M ↪ Fin N) (x : Fin M → RowSlice N d)
    (S : Finset (Fin M)) {j : Fin M} (hj : j ∈ P.uniquePairs a x S)
    (ω : Fin M → Bool) (v : EuclideanSpace ℂ (Fin M)) {u : ℝ}
    (hu : 0 < u) (h : ∀ i ∈ S, 9*u ≤ ‖v i‖) :
    if ω j then 8*u ≤ ‖(visible a x)ᴴ.toEuclideanLin v j -
      (visible a (switchRows a (P.byPairs S ω) x))ᴴ.toEuclideanLin v j‖
    else (visible a x)ᴴ.toEuclideanLin v j =
      (visible a (switchRows a (P.byPairs S ω) x))ᴴ.toEuclideanLin v j := by
  have hl : j ∈ P.L := (Finset.mem_filter.mp hj).1
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    visible_switch]
  split <;> rename_i hω
  · obtain ⟨i, hi, hi1, hi2⟩ := P.single_pair_entry a x S hj
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [byPairs, if_pos hi, P.toggle_left ω hl, if_pos hω, ← sub_mul,
        ← star_sub, norm_mul, norm_star, hi1, one_mul]
      linarith [h i hi]
    · intro k _ hki
      by_cases hk : k ∈ S
      · rw [byPairs, if_pos hk, P.toggle_left ω hl, if_pos hω, hi2 k hk hki, sub_self]
      simp [byPairs, hk]
    simp
  · apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k ∈ S
    · rw [byPairs, if_pos hk, P.toggle_left ω hl, if_neg hω]
    simp [byPairs, hk]

end Pairing

end Divergent

end CircularLaw
