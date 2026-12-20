import CircularLaw.DivRowCompression

/-!
# Representatives of disjoint column pairs on the visible positions
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {M N : ℕ}

/-- Partition the visible labels into pairs, leaving at most one exception. -/
structure Pairing (M : ℕ) where
  L : Finset (Fin M)
  R : Finset (Fin M)
  p : Equiv.Perm (Fin M)
  disj : Disjoint L R
  cover : M ≤ L.card + R.card + 1
  inv : Function.Involutive p
  left : ∀ i ∈ L, p i ∈ R
  right : ∀ i ∈ R, p i ∈ L
  other : ∀ i ∉ L, i ∉ R → p i = i

theorem has_pairing (M : ℕ) : Nonempty (Pairing M) := by
  obtain ⟨L, -, hc⟩ := Finset.exists_subset_card_eq
    (show M/2 ≤ (Finset.univ : Finset (Fin M)).card by simp; omega)
  obtain ⟨R, hr, hd⟩ := exists_match (S := L) (T := L) (by rw [hc, Fintype.card_fin]; omega)
  obtain ⟨p, hi, hl, hr', ho⟩ := matched_permutation L R hd hr
  exact ⟨⟨L,R,p,hd,by omega,hi,hl,hr',ho⟩⟩

namespace Pairing
variable (P : Pairing M)

def rep (j : Fin M) : Fin M := if j ∈ P.R then P.p j else j

theorem rep_left {j : Fin M} (hj : j ∈ P.L) : P.rep j = j :=
  if_neg (Finset.disjoint_left.mp P.disj hj)

theorem rep_invariant (j : Fin M) : P.rep (P.p j) = P.rep j := by
  by_cases hj : j ∈ P.L
  · rw [P.rep_left hj, rep, if_pos (P.left _ hj), P.inv j]
  by_cases hr : j ∈ P.R
  · rw [P.rep_left (P.right _ hr), rep, if_pos hr]
  rw [P.other j hj hr]

def toggle (ω : Fin M → Bool) : Equiv.Perm (Fin M) :=
  let f := fun j => if ω (P.rep j) then P.p j else j
  have h : Function.Involutive f := by
    intro j
    by_cases hj : ω (P.rep j) = true
    · simp only [f, if_pos hj, P.rep_invariant, P.inv j]
    · simp only [f, if_neg hj]
  ⟨f, f, h, h⟩

theorem toggle_left (ω : Fin M → Bool) {j : Fin M} (hj : j ∈ P.L) :
    P.toggle ω j = if ω j then P.p j else j := by
  change (if ω (P.rep j) then P.p j else j) = _
  rw [P.rep_left hj]

def box (a : Fin M ↪ Fin N) (j : Fin N) : Fin N :=
  if j ∈ P.R.map a then P.p.viaEmbedding a j else j

theorem box_pullback (a : Fin M ↪ Fin N) (j : Fin N) (T : Finset (Fin N))
    (h : P.box a j ∈ T) : j ∈ T ∪ T.map (P.p.viaEmbedding a).symm.toEmbedding := by
  unfold box at h
  split at h
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr
      ⟨_, h, (P.p.viaEmbedding a).symm_apply_apply j⟩))
  · exact Finset.mem_union.mpr (Or.inl h)

theorem box_visible (a : Fin M ↪ Fin N) (j : Fin M) : P.box a (a j) = a (P.rep j) := by
  by_cases h : j ∈ P.R
  · simp [box, rep, h, Equiv.Perm.viaEmbedding_apply]
  · simp [box, rep, h]

theorem box_eq (a : Fin M ↪ Fin N) {j : Fin M} (hj : j ∈ P.L) (l : Fin N) :
    P.box a l = a j ↔ l = a j ∨ l = a (P.p j) := by
  constructor
  · intro he
    unfold box at he
    split at he
    · have hs : P.p.viaEmbedding a (a (P.p j)) = a j := by
        rw [Equiv.Perm.viaEmbedding_apply, P.inv j]
      exact Or.inr ((P.p.viaEmbedding a).injective (he.trans hs.symm))
    exact Or.inl he
  · rintro (rfl | rfl)
    · rw [P.box_visible, P.rep_left hj]
    · rw [P.box_visible, P.rep_invariant, P.rep_left hj]

theorem box_avoid (a : Fin M ↪ Fin N) (l : Fin N) : P.box a l ∉ P.R.map a := by
  intro h
  by_cases hl : l ∈ P.R.map a
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hl
    rw [P.box_visible, rep, if_pos hj, Finset.mem_map'] at h
    exact Finset.disjoint_left.mp P.disj (P.right _ hj) h
  · rw [box, if_neg hl] at h
    exact hl h

end Pairing

end Divergent

end CircularLaw
