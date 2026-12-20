import CircularLaw.DivSingles

/-!
# Deleting hidden and diagonal labels from the adjoint witnesses
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

theorem single_column_iff {m n d : ℕ} (rows : Fin m → RowSlice n d)
    (S : Finset (Fin m)) (j : Fin n) :
    j ∈ singleBoxes rows S id ↔
    ∃ i ∈ S, j ∈ (rows i).val ∧ ∀ i' ∈ S, j ∈ (rows i').val → i' = i := by
  rw [singleBoxes, singles_iff]
  constructor
  · rintro ⟨⟨i, l⟩, h, he, hall⟩
    change l = j at he
    subst l
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp h
    refine ⟨i, hi, hj, fun i' hi' hj' => ?_⟩
    exact congrArg Sigma.fst (hall ⟨i',j⟩ (Finset.mem_sigma.mpr ⟨hi',hj'⟩) rfl)
  · rintro ⟨i, hi, hj, hall⟩
    refine ⟨⟨i,j⟩, Finset.mem_sigma.mpr ⟨hi,hj⟩, rfl, ?_⟩
    rintro ⟨i', l⟩ h he
    change l = j at he
    subst l
    obtain ⟨hi', hj'⟩ := Finset.mem_sigma.mp h
    have := hall i' hi' hj'
    subst i'
    rfl

theorem single_column_bound {m n d : ℕ} (rows : Fin m → RowSlice n d)
    (a : Fin m ↪ Fin n) (S : Finset (Fin m)) {β : ℝ} (hβ : β ≤ 1) :
    (singleBoxes rows S id).card ≤ n - m + S.card +
      (matrixUniqueNeighbourhood (visible a rows)ᴴ (Function.Embedding.refl _) β S).card := by
  let U := matrixUniqueNeighbourhood (visible a rows)ᴴ (Function.Embedding.refl _) β S
  have hcover : singleBoxes rows S id ⊆ (Finset.univ.map a)ᶜ ∪ S.map a ∪ U.map a := by
    intro j hj
    by_cases h : j ∈ Finset.univ.map a
    · obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp h
      by_cases hl : l ∈ S
      · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr
          (Finset.mem_map.mpr ⟨l, hl, rfl⟩))))
      refine Finset.mem_union.mpr (.inr (Finset.mem_map.mpr ⟨l, ?_, rfl⟩))
      obtain ⟨i, hi, hi', huniq⟩ := (single_column_iff rows S (a l)).mp hj
      simp only [U, matrixUniqueNeighbourhood, Finset.mem_filter, Finset.mem_univ, true_and]
      refine Or.inl ⟨hl, i, hi, ?_, ?_⟩
      · simpa [visible, rowEntry, hi'] using hβ
      intro k hk hki
      have hmiss : a l ∉ (rows k).val := fun h => hki (huniq k hk h)
      simp [visible, rowEntry, hmiss]
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl (Finset.mem_compl.mpr h))))
  apply (Finset.card_le_card hcover).trans
  apply (Finset.card_union_le _ _).trans
  apply (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans
  simp only [Finset.card_map, Finset.card_compl, Finset.card_univ, Fintype.card_fin, U, le_refl]

theorem adjoint_witness_bound {m n d : ℕ} (rows : Fin m → RowSlice n d)
    (a : Fin m ↪ Fin n) (S : Finset (Fin m)) {β : ℝ} (hβ : β ≤ 1)
    (hd : 32 ≤ d) (hSmall : 128 ≤ Real.log ((n : ℝ) / ((d : ℝ) * S.card)))
    (hSn : 0 < S.card) (hn : 0 < n)
    (hLoss : 4 * (n - m) ≤ d * S.card)
    (hOut : 15 / 16 * (d : ℝ) * S.card ≤ (rowSliceOutNeighbours S rows).card) :
    sourceGraphExpansion n d S.card ≤
      ((matrixUniqueNeighbourhood (visible a rows)ᴴ (Function.Embedding.refl _) β S).card : ℝ) := by
  have hu := singleBoxes_bound rows S id
  rw [Finset.image_id] at hu
  have hl := single_column_bound rows a S hβ
  have h₁ := hu.trans (Nat.add_le_add_left hl _)
  have h₂ := Nat.mul_le_mul_right S.card hd
  have hdR : 32 ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog : 128 ≤ Real.log ((n : ℝ) / S.card) := by
    refine hSmall.trans (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity)
      (by positivity) ?_))
    nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  apply le_trans (b := (d : ℝ) * S.card / 2)
  · exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
  · have hCast : 2 * ((rowSliceOutNeighbours S rows).card : ℝ) ≤
        (d : ℝ) * S.card + (((n - m : ℕ) : ℝ) + S.card +
        ((matrixUniqueNeighbourhood (visible a rows)ᴴ (Function.Embedding.refl _) β S).card : ℝ)) :=
      by exact_mod_cast h₁
    have hLossR : 4 * ((n - m : ℕ) : ℝ) ≤ (d : ℝ) * S.card := by exact_mod_cast hLoss
    have h₂R : 32 * (S.card : ℝ) ≤ (d : ℝ) * S.card := by exact_mod_cast h₂
    linarith

end Divergent

end CircularLaw
