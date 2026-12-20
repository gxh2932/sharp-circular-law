import CircularLaw.DivWitnessTilt
import CircularLaw.RowWitnessBounds

/-!
# Witnesses in a restricted slice, including unmatched columns
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

/-- Restrict the indicators of full $d$-sets to a family of visible labels. -/
def visible {ρ ι : Type*} {N d : ℕ} (a : ι ↪ Fin N)
    (rows : ρ → RowSlice N d) : Matrix ρ ι ℂ :=
  Matrix.of (fun i j => rowEntry (rows i) (a j))

def witness {ρ ι : Type*} {N d : ℕ} (e : ρ ↪ ι) (a : ι ↪ Fin N)
    (S : Finset ι) (i : ρ) (row : RowSlice N d) : Prop :=
  if e i ∈ S then ¬∃ p ∈ S.map a, p ∈ row.val
  else uniqueRowWitness (S.map a) (S.map a) row

theorem witness_count {ρ ι : Type*} [Fintype ρ] {N d : ℕ}
    (e : ρ ↪ ι) (a : ι ↪ Fin N) (S : Finset ι) (rows : ρ → RowSlice N d)
    {β : ℝ} (hβ : β ≤ 1) :
    coordinateEventCount (witness e a S) rows ≤
      (matrixUniqueNeighbourhood (visible a rows) e β S).card := by
  apply Finset.card_le_card
  intro i hi
  have hw : witness e a S i (rows i) := (Finset.mem_filter.mp hi).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_cases h : e i ∈ S
  · simp only [witness, if_pos h] at hw
    right
    refine ⟨h, fun j hj => ?_⟩
    have hmiss : a j ∉ (rows i).val := fun hmem =>
      hw ⟨a j, Finset.mem_map.mpr ⟨j, hj, rfl⟩, hmem⟩
    simp [visible, rowEntry, hmiss]
  · simp only [witness, if_neg h, uniqueRowWitness] at hw
    obtain ⟨p, hp, heq⟩ := hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hp
    have hmem : a j ∈ (rows i).val :=
      (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_singleton_self (a j) :
        a j ∈ (rows i).val ∩ S.map a)).1
    refine Or.inl ⟨h, j, hj, ?_, ?_⟩
    · simpa [visible, rowEntry, hmem] using hβ
    intro k hk hkj
    have hmiss : a k ∉ (rows i).val := by
      intro hm
      have hi' := Finset.mem_inter.mpr
        ⟨hm, (Finset.mem_map.mpr ⟨k, hk, rfl⟩ : a k ∈ S.map a)⟩
      rw [heq, Finset.mem_singleton] at hi'
      exact hkj (a.injective hi')
    simp [visible, rowEntry, hmiss]

theorem visible_unique_lower_tail {ρ ι : Type*} [Fintype ρ] {N d : ℕ}
    (hN : 2 ≤ N) (hd : 0 < d) (hdN : d ≤ N) (e : ρ ↪ ι)
    (a : ι ↪ Fin N) (S : Finset ι) {β t : ℝ} (hβ : β ≤ 1)
    (ht : 0 ≤ t) (het : Real.exp (-t) ≤ 1 / 2)
    (hsmall : 4 * d * S.card ≤ N) (u : ℝ) :
    uniformProbability (fun rows : ρ → RowSlice N d =>
      ((matrixUniqueNeighbourhood (visible a rows) e β S).card : ℝ) < u) ≤
      Real.exp (t * u) * ((d : ℝ) * S.card / N + Real.exp (-t)) ^
        (bernoulliUniqueInsideRows e S).card *
      Real.exp (-((Fintype.card ρ - (bernoulliUniqueInsideRows e S).card : ℕ) : ℝ) *
        ((d : ℝ) * S.card / N) / 4) := by
  letI : Nonempty (RowSlice N d) := rowSlice_nonempty hdN
  refine (uniformProbability_mono (E := fun rows : ρ → RowSlice N d =>
    ((matrixUniqueNeighbourhood (visible a rows) e β S).card : ℝ) < u)
    (F := fun rows => (coordinateEventCount (witness e a S) rows : ℝ) < u)
    (fun rows h => lt_of_le_of_lt (Nat.cast_le.mpr (witness_count e a S rows hβ)) h)).trans ?_
  apply witness_tilt _ _ ht het
  · intro i hi
    have h : e i ∈ S := (Finset.mem_filter.mp hi).2
    have hEq : witness (d := d) e a S i = fun row : RowSlice N d =>
        ¬∃ p ∈ S.map a, p ∈ row.val := by funext row; simp only [witness, if_pos h]
    rw [hEq, uniformProbability_not, sub_sub_cancel]
    simpa only [Finset.card_map] using row_slice_hit_set_probability hd hdN (S.map a)
  · intro i hi
    have h : e i ∉ S := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hEq : witness (d := d) e a S i = uniqueRowWitness (S.map a) (S.map a) := by
      funext row; simp only [witness, if_neg h]
    rw [hEq, div_div, mul_comm (N : ℝ) 2]
    simpa only [Finset.card_map] using small_set_unique_witness_probability hN hd hdN
      (S.map a) (S.map a) (Finset.Subset.refl _) (by rwa [Finset.card_map])

end Divergent

end CircularLaw
