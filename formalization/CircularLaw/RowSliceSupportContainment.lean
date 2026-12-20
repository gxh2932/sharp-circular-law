import CircularLaw.RowSliceOutNeighbours
import CircularLaw.RowSliceOutExpansion

/-!
# Entire row supports inside a fixed column set

This is the opposite inclusion from a fixed set contained in a random row.
Exact slice cardinalities and independent selected rows give the probability
needed to count small out-neighborhoods without losing the logarithmic ratio.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace CircularLaw

theorem card_row_slices_supported_in {n d : ℕ} (T : Finset (Fin n)) :
    Nat.card {s : RowSlice n d // s.val ⊆ T} = T.card.choose d := by
  let e : {s : RowSlice n d // s.val ⊆ T} ≃ {s : Finset (Fin n) // s ∈ T.powersetCard d} :=
    { toFun := fun s => ⟨s.val.val, Finset.mem_powersetCard.mpr ⟨s.property, s.val.property⟩⟩
      invFun := fun s => ⟨⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩,
        (Finset.mem_powersetCard.mp s.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard]

theorem row_slice_support_containment_probability {n d : ℕ} (T : Finset (Fin n)) :
    uniformProbability (fun s : RowSlice n d => s.val ⊆ T) =
      (T.card.choose d : ℝ) / n.choose d := by
  rw [uniformProbability, card_row_slices_supported_in, Nat.card_eq_fintype_card, card_rowSlice]

theorem row_slice_support_containment_probability_le {n d : ℕ}
    (hn : 0 < n) (hdn : d ≤ n) (T : Finset (Fin n)) :
    uniformProbability (fun s : RowSlice n d => s.val ⊆ T) ≤ ((T.card : ℝ) / n) ^ d := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hChoose : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hdn
  have hCard : T.card ≤ n := by simpa using T.card_le_univ
  rw [row_slice_support_containment_probability, div_pow]
  apply (div_le_div_iff₀ hChoose (pow_pos hnR d)).mpr
  simpa only [mul_comm] using choose_ratio_power_bound hCard d

theorem out_neighbours_subset_iff {m n d : ℕ} (rows : Fin m → RowSlice n d)
    (S : Finset (Fin m)) (T : Finset (Fin n)) :
    rowSliceOutNeighbours S rows ⊆ T ↔ ∀ i ∈ S, (rows i).val ⊆ T := by
  constructor
  · intro h i hi j hj
    exact h ((mem_rowSliceOutNeighbours S rows j).mpr ⟨i, hi, hj⟩)
  · intro h j hj
    obtain ⟨i, hi, hiRow⟩ := (mem_rowSliceOutNeighbours S rows j).mp hj
    exact h i hi hiRow

theorem row_slice_out_neighbour_containment_probability {m n d : ℕ}
    (hn : 0 < n) (hdn : d ≤ n) (S : Finset (Fin m)) (T : Finset (Fin n)) :
    uniformProbability (fun rows : Fin m → RowSlice n d => rowSliceOutNeighbours S rows ⊆ T) ≤
      ((T.card : ℝ) / n) ^ (d * S.card) := by
  letI : Nonempty (RowSlice n d) := rowSlice_nonempty hdn
  let E := fun i : Fin m => fun s : RowSlice n d => i ∈ S → s.val ⊆ T
  have hEvent : (fun rows : Fin m → RowSlice n d => rowSliceOutNeighbours S rows ⊆ T) =
      (fun rows => ∀ i, E i (rows i)) := by
    funext rows
    exact propext (out_neighbours_subset_iff rows S T)
  rw [hEvent, uniformProbability_pi]
  have hPoint (i : Fin m) : uniformProbability (E i) ≤
      if i ∈ S then ((T.card : ℝ) / n) ^ d else 1 := by
    by_cases hi : i ∈ S
    · simpa only [E, hi, true_implies, if_pos] using row_slice_support_containment_probability_le hn hdn T
    · simp [E, hi, uniformProbability_true]
  calc
    _ ≤ ∏ i : Fin m, if i ∈ S then ((T.card : ℝ) / n) ^ d else 1 :=
      Finset.prod_le_prod (fun _ _ => uniformProbability_nonneg _) (fun i _ => hPoint i)
    _ = (((T.card : ℝ) / n) ^ d) ^ S.card := by rw [Fintype.prod_ite_mem, Finset.prod_const]
    _ = _ := (pow_mul _ _ _).symm

theorem row_slice_small_out_neighbour_counting {n d k u : ℕ}
    (hn : 0 < n) (hdn : d ≤ n) (hu : u ≤ n) :
    uniformProbability (fun rows : RowSliceMatrix n d =>
      ∃ S : Finset (Fin n), S.card = k ∧ (rowSliceOutNeighbours S rows).card ≤ u) ≤
      (n.choose k : ℝ) * n.choose u * ((u : ℝ) / n) ^ (d * k) := by
  let A := (Finset.univ : Finset (Fin n)).powersetCard k
  let B := (Finset.univ : Finset (Fin n)).powersetCard u
  let E := fun S T : Finset (Fin n) => fun rows : RowSliceMatrix n d => rowSliceOutNeighbours S rows ⊆ T
  have hCover : ∀ rows : RowSliceMatrix n d,
      (∃ S : Finset (Fin n), S.card = k ∧ (rowSliceOutNeighbours S rows).card ≤ u) →
      ∃ S ∈ A, ∃ T ∈ B, E S T rows := by
    intro rows h
    obtain ⟨S, hS, hSmall⟩ := h
    obtain ⟨T, hST, hCard⟩ := Finset.exists_superset_card_eq hSmall (by simpa using hu : u ≤ Fintype.card (Fin n))
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩,
      T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hCard⟩, hST⟩
  apply (uniformProbability_mono hCover).trans ((uniformProbability_finset_exists_le A _).trans ?_)
  calc
    _ ≤ ∑ S ∈ A, ∑ T ∈ B, uniformProbability (E S T) := by
      exact Finset.sum_le_sum (fun S _ => uniformProbability_finset_exists_le B (E S))
    _ ≤ ∑ _S ∈ A, ∑ _T ∈ B, ((u : ℝ) / n) ^ (d * k) := by
      apply Finset.sum_le_sum
      intro S hS
      apply Finset.sum_le_sum
      intro T hT
      have hSCard := (Finset.mem_powersetCard.mp hS).2
      have hTCard := (Finset.mem_powersetCard.mp hT).2
      simpa only [E, hSCard, hTCard] using row_slice_out_neighbour_containment_probability hn hdn S T
    _ = _ := by simp [A, B]; ring

end CircularLaw
