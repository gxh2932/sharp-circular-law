import CircularLaw.DivSwapReference

/-!
# Reindexing rows that avoid the sample block
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

variable {N d s : ℕ}

def outside (D : Finset (Fin N)) := Finset.univ \ D

theorem outside_card (D : Finset (Fin N)) : (outside D).card = N - D.card := by
  simp [outside,Finset.card_sdiff_of_subset]

theorem avoids_iff (D : Finset (Fin N)) (x : RowSlice N d) :
    ¬touch D x ↔ x.val ⊆ outside D := by
  constructor
  · intro h i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hd => h ⟨i,hd,hi⟩⟩
  · rintro hh ⟨i,hi,hx⟩
    exact (Finset.mem_sdiff.mp (hh hx)).2 hi

def avoidEquiv (D : Finset (Fin N)) (d : ℕ) :
    {x : RowSlice N d // ¬touch D x} ≃ RowSlice (outside D).card d :=
  (Equiv.subtypeEquivRight (avoids_iff D)).trans (rowSliceSupportedEquiv (outside D) d)

def includeVisible (f : Fin s ↪ Fin N) {D : Finset (Fin N)} (hD : Disjoint D (seen f)) :
    Fin s ↪ outside D where
  toFun i := ⟨f i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
    Finset.disjoint_right.mp hD (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩⟩
  inj' := fun _ _ h => f.injective (congrArg Subtype.val h)

def referenceLabels (f : Fin s ↪ Fin N) {D : Finset (Fin N)} (hD : Disjoint D (seen f)) :
    Fin s ↪ Fin (outside D).card :=
  (includeVisible f hD).trans (coordinateSubsetEquivFin (outside D)).toEmbedding

theorem entry_match (f : Fin s ↪ Fin N) {D : Finset (Fin N)} (hD : Disjoint D (seen f))
    (x : RowSlice N d) (hx : ¬touch D x) (i : Fin s) :
    rowEntry (avoidEquiv D d ⟨x,hx⟩) (referenceLabels f hD i) = rowEntry x (f i) := by
  have he : referenceLabels f hD i ∈ (avoidEquiv D d ⟨x,hx⟩).val ↔ f i ∈ x.val := by
    change (coordinateSubsetEquivFin (outside D)).toEmbedding (includeVisible f hD i) ∈
      (x.val.subtype (fun j => j ∈ outside D)).map (coordinateSubsetEquivFin (outside D)).toEmbedding ↔ _
    rw [Finset.mem_map', Finset.mem_subtype]
    rfl
  simp only [rowEntry,he]

theorem change_support (f : Fin s ↪ Fin N) {D : Finset (Fin N)} (hD : Disjoint D (seen f))
    (z : ℂ) (x : Fin s → RowSlice N d) (y : Fin s → RowSlice (outside D).card d)
    (hm : ∀ i (hi : ¬touch D (x i)), y i = avoidEquiv D d ⟨x i,hi⟩) :
    ∀ i ∉ drawSet (touch D) x, ∀ j,
      ((sample (referenceLabels f hD) z y)ᴴ-(sample f z x)ᴴ) j i = 0 := by
  intro i hi j
  rw [mem_draw] at hi
  rw [Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.conjTranspose_apply,
    sample_apply,sample_apply,hm i hi,entry_match, sub_self]

end Divergent

end CircularLaw
