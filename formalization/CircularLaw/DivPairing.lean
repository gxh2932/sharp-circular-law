import CircularLaw.DivCompressed

/-!
# Disjoint matched coordinates and exact row permutations
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

/-- Construct a matching without choosing an ordering of either side. -/
theorem matched_permutation {ι : Type*} (S T : Finset ι) (hd : Disjoint S T)
    (hc : S.card = T.card) :
    ∃ p : Equiv.Perm ι, Function.Involutive p ∧
      (∀ i ∈ S, p i ∈ T) ∧ (∀ i ∈ T, p i ∈ S) ∧ (∀ i ∉ S, i ∉ T → p i = i) := by
  let e : S ≃ T := Fintype.equivOfCardEq (by simpa using hc)
  let f := fun i : ι => if hi : i ∈ S then (e ⟨i,hi⟩).val else
    if hj : i ∈ T then (e.symm ⟨i,hj⟩).val else i
  have hS (i : ι) (hi : i ∈ S) : f i = (e ⟨i,hi⟩).val := dif_pos hi
  have hT (i : ι) (hi : i ∈ T) : f i = (e.symm ⟨i,hi⟩).val := by
    have hn : i ∉ S := fun h => Finset.disjoint_left.mp hd h hi
    simp only [f, dif_neg hn, dif_pos hi]
  have hO (i : ι) (hi : i ∉ S) (hj : i ∉ T) : f i = i := by
    simp only [f, dif_neg hi, dif_neg hj]
  have hf : Function.Involutive f := by
    intro i
    by_cases hi : i ∈ S
    · rw [hS i hi, hT _ (e ⟨i,hi⟩).property]
      simp
    by_cases hj : i ∈ T
    · rw [hT i hj, hS _ (e.symm ⟨i,hj⟩).property]
      simp
    rw [hO i hi hj, hO i hi hj]
  refine ⟨⟨f,f,hf,hf⟩, hf, ?_, ?_, hO⟩
  · intro i hi
    change f i ∈ T
    rw [hS i hi]
    exact Subtype.property _
  · intro i hi
    change f i ∈ S
    rw [hT i hi]
    exact Subtype.property _

theorem exists_match {ι : Type*} [Fintype ι] {S T : Finset ι}
    (h : S.card + T.card ≤ Fintype.card ι) :
    ∃ U : Finset ι, S.card = U.card ∧ Disjoint T U := by
  have hs : S.card ≤ Tᶜ.card := by rw [Finset.card_compl]; omega
  obtain ⟨U, hu, hc⟩ := Finset.exists_subset_card_eq hs
  exact ⟨U, hc.symm, Finset.disjoint_left.mpr (fun j hj huj => Finset.mem_compl.mp (hu huj) hj)⟩

/-- Pull a row back along a permutation, so the coordinate formula is covariant. -/
def permuteRow {N d : ℕ} (p : Equiv.Perm (Fin N)) : Equiv.Perm (RowSlice N d) where
  toFun R := ⟨R.val.map p.symm.toEmbedding, by rw [Finset.card_map, R.property]⟩
  invFun R := ⟨R.val.map p.toEmbedding, by rw [Finset.card_map, R.property]⟩
  left_inv R := by
    ext j
    simp
  right_inv R := by
    ext j
    simp

theorem permute_entry {N d : ℕ} (p : Equiv.Perm (Fin N)) (R : RowSlice N d) (j : Fin N) :
    rowEntry (permuteRow p R) j = rowEntry R (p j) := by
  have he : j ∈ (permuteRow p R).val ↔ p j ∈ R.val := by
    change j ∈ R.val.map p.symm.toEmbedding ↔ _
    simp
  simp [rowEntry, he]

def switchRows {M N B d : ℕ} (a : Fin B ↪ Fin N) (p : Fin M → Equiv.Perm (Fin B)) :
    Equiv.Perm (Fin M → RowSlice N d) :=
  Equiv.piCongrRight (fun i => permuteRow ((p i).viaEmbedding a))

theorem visible_switch {M N B d : ℕ} (a : Fin B ↪ Fin N) (p : Fin M → Equiv.Perm (Fin B))
    (x : Fin M → RowSlice N d) (i : Fin M) (j : Fin B) :
    visible a (switchRows a p x) i j = visible a x i (p i j) := by
  change rowEntry (permuteRow ((p i).viaEmbedding a) (x i)) (a j) = _
  rw [permute_entry, Equiv.Perm.viaEmbedding_apply]
  rfl

end Divergent

end CircularLaw
