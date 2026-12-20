import CircularLaw.DivRightWitness
import CircularLaw.BernoulliExposureSmallExpansionProbability
import CircularLaw.MeasureModel

/-!
# Summing matched and unmatched slice witnesses over supports
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw.Divergent

open scoped NNReal

theorem small_probability {N d ell : ℕ} (hN : 0 < N) {p : ℝ≥0}
    (hDegree : (d : ℝ) = (N : ℝ) * p) (hs : 4 * d * ell ≤ N) :
    (ell : ℝ) * p ≤ 1 / 2 := by
  have hi : 4 * (d : ℝ) * ell ≤ N := by exact_mod_cast hs
  rw [hDegree] at hi
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  apply le_of_mul_le_mul_left _ hn
  nlinarith

theorem visible_ambient_small_set_fixed_expansion_failure
    {ρ ι : Type*} [Fintype ρ] [DecidableEq ρ] {N ell : ℕ}
    (hN : 0 < N) (hell : 0 < ell)
    (hRows : 3 * (N : ℝ) / 4 ≤ Fintype.card ρ)
    {d : ℕ} (hdN : d ≤ N) (a : ι ↪ Fin N) (p : ℝ≥0) {β : ℝ}
    (hDegree : (d : ℝ) = (N : ℝ) * p) (hd : 2 ≤ (d : ℝ))
    (hs : 4 * d * ell ≤ N) (hL : 1 ≤ Real.log ((N : ℝ) / ell))
    (hβOne : β ≤ 1) (e : ρ ↪ ι) (S : Finset ι) (hS : S.card = ell) :
    (finiteUniformMeasure (ρ → RowSlice N d)).real {x |
      ((matrixUniqueNeighbourhood (visible a x) e β S).card : ℝ) <
        sourceGraphExpansion N d ell} ≤
      Real.exp ((ell : ℝ) * (d / Real.log ((N : ℝ) / ell)) +
        ((bernoulliUniqueInsideRows e S).card : ℝ) *
          (Real.log (d + 1) - Real.log ((N : ℝ) / ell)) - d * ell / 8) := by
  have hSmall := small_probability hN hDegree hs
  let L := Real.log ((N : ℝ) / ell)
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have he : 0 < (ell : ℝ) := by exact_mod_cast hell
  have hLp : 0 < L := by dsimp [L]; linarith
  have hRatio : 0 < (N : ℝ) / ell := div_pos hn he
  have hExp : Real.exp (-L) ≤ 1 / 2 := by
    apply (Real.exp_le_exp.mpr (by dsimp [L]; linarith : -L ≤ -1)).trans
    exact Real.exp_neg_one_lt_half.le
  have hExpEq : Real.exp (-L) = (ell : ℝ) / N := by
    rw [Real.exp_neg, Real.exp_log hRatio, inv_div]
  have hInsideLe : (bernoulliUniqueInsideRows e S).card ≤ ell :=
    (bernoulli_unique_inside_rows_card_le e S).trans_eq hS
  have hOutside := small_set_ambient_outside_rows_lower hN hRows hInsideLe
    (Finset.card_le_univ _) p hDegree hd hSmall
  have hFactorEq : (ell : ℝ) * p + Real.exp (-L) = Real.exp (Real.log (d + 1) - L) := by
    rw [hExpEq, Real.exp_sub, Real.exp_log (by linarith : 0 < (d : ℝ) + 1), Real.exp_log hRatio, hDegree]
    field_simp
  have hN' : 2 ≤ N := by
    have : 2 ≤ d := by exact_mod_cast hd
    omega
  have hTail := visible_unique_lower_tail hN' (d := d)
    (by have : 2 ≤ d := by exact_mod_cast hd
        omega) hdN e a S hβOne hLp.le hExp
    (by rwa [hS]) (sourceGraphExpansion N d ell)
  have heq : (d : ℝ) * ell / N = (ell : ℝ) * p := by
    rw [hDegree]
    field_simp
  rw [finiteUniformMeasure_real]
  simp only [hS, heq] at hTail
  apply hTail.trans
  rw [hFactorEq, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hThreshold : L * sourceGraphExpansion N d ell = (ell : ℝ) * ((d : ℝ) / L) := by
    dsimp [sourceGraphExpansion, L]
    field_simp
  rw [hThreshold]
  dsimp only [L]
  linarith

theorem visible_small_set_family_expansion_failure
    {N M C ell q : ℕ} (hN : 0 < N) (hMN : M ≤ N) (hell : 0 < ell)
    (hRows : 3 * (N : ℝ) / 4 ≤ M) (hq : q ≤ ell)
    {d : ℕ} (hdN : d ≤ N) (a : Fin C ↪ Fin N) (p : ℝ≥0) {β : ℝ}
    (hDegree : (d : ℝ) = (N : ℝ) * p) (hd : 2 ≤ (d : ℝ))
    (hs : 4 * d * ell ≤ N) (hL : 1 ≤ Real.log ((N : ℝ) / ell))
    (hβOne : β ≤ 1) (e : Fin M ↪ Fin C)
    (f : Finset (Fin M) → Finset (Fin C))
    (hCard : ∀ T, T.card = q → (f T).card = ell)
    (hInside : ∀ T, T.card = q → (bernoulliUniqueInsideRows e (f T)).card = q) :
    (finiteUniformMeasure (Fin M → RowSlice N d)).real {x |
      ∃ T : Finset (Fin M), T.card = q ∧
        ((matrixUniqueNeighbourhood (visible a x) e β (f T)).card : ℝ) <
          sourceGraphExpansion N d ell} ≤
      Real.exp ((ell : ℝ) * (2 + Real.log (d + 1) + d / Real.log ((N : ℝ) / ell) - (d : ℝ) / 8)) := by
  by_cases hqM : q ≤ M
  · let F := (Finset.univ : Finset (Fin M)).powersetCard q
    let E := fun T : Finset (Fin M) => {x : Fin M → RowSlice N d |
      ((matrixUniqueNeighbourhood (visible a x) e β (f T)).card : ℝ) <
        sourceGraphExpansion N d ell}
    let Q := (ell : ℝ) * (d / Real.log ((N : ℝ) / ell)) +
      (q : ℝ) * (Real.log (d + 1) - Real.log ((N : ℝ) / ell)) - d * ell / 8
    have hFixed (T : Finset (Fin M)) (hT : T ∈ F) :
        (finiteUniformMeasure (Fin M → RowSlice N d)).real (E T) ≤ Real.exp Q := by
      have hTc := (Finset.mem_powersetCard.mp hT).2
      have h := visible_ambient_small_set_fixed_expansion_failure hN hell
        (by simpa only [Fintype.card_fin] using hRows) hdN a p hDegree hd hs hL
        hβOne e (f T) (hCard T hTc)
      simpa only [hInside T hTc] using h
    have hEvent : {x : Fin M → RowSlice N d | ∃ T : Finset (Fin M), T.card = q ∧ x ∈ E T} =
        ⋃ T ∈ F, E T := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨T, hTc, hx⟩
        exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc⟩, hx⟩
      · rintro ⟨T, hT, hx⟩
        exact ⟨T, (Finset.mem_powersetCard.mp hT).2, hx⟩
    change (finiteUniformMeasure (Fin M → RowSlice N d)).real {x | ∃ T, T.card = q ∧ x ∈ E T} ≤ _
    rw [hEvent]
    calc
      _ ≤ ∑ T ∈ F, (finiteUniformMeasure (Fin M → RowSlice N d)).real (E T) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _T ∈ F, Real.exp Q := Finset.sum_le_sum hFixed
      _ = (M.choose q : ℝ) * Real.exp Q := by
        simp only [Finset.sum_const, nsmul_eq_mul, F, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := small_set_subset_entropy_cancellation hN hMN hell hq hqM (by linarith)
  · have hEmpty : {x : Fin M → RowSlice N d | ∃ T : Finset (Fin M), T.card = q ∧
        ((matrixUniqueNeighbourhood (visible a x) e β (f T)).card : ℝ) <
          sourceGraphExpansion N d ell} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨T, hT, _⟩
      have hBound : T.card ≤ M := by simpa only [Fintype.card_fin] using Finset.card_le_univ T
      omega
    rw [hEmpty, measureReal_empty]
    exact (Real.exp_pos _).le

theorem visible_small_set_family_expansion_source_range
    {N M C ell q : ℕ} (hN : 0 < N) (hMN : M ≤ N) (hell : 0 < ell)
    (hRows : 3 * (N : ℝ) / 4 ≤ M) (hq : q ≤ ell)
    {d : ℕ} (hdN : d ≤ N) (a : Fin C ↪ Fin N) (p : ℝ≥0) {β : ℝ}
    (hDegree : (d : ℝ) = (N : ℝ) * p) (hd : Real.exp 64 ≤ d)
    (hs : 4 * d * ell ≤ N) (hβOne : β ≤ 1)
    (e : Fin M ↪ Fin C) (f : Finset (Fin M) → Finset (Fin C))
    (hCard : ∀ T, T.card = q → (f T).card = ell)
    (hInside : ∀ T, T.card = q → (bernoulliUniqueInsideRows e (f T)).card = q) :
    (finiteUniformMeasure (Fin M → RowSlice N d)).real {x |
      ∃ T : Finset (Fin M), T.card = q ∧
        ((matrixUniqueNeighbourhood (visible a x) e β (f T)).card : ℝ) <
          sourceGraphExpansion N d ell} ≤ Real.exp (-(d : ℝ) * ell / 16) := by
  have hSmall := small_probability hN hDegree hs
  have hL := ambient_small_set_log_ratio_source_range hN hell p hDegree hd hSmall
  have hdLarge := large_expansion_degree_exp_lower.trans hd
  apply (visible_small_set_family_expansion_failure hN hMN hell hRows hq hdN a p hDegree
    (by linarith) hs (by linarith) hβOne e f hCard hInside).trans
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (ambient_small_set_expansion_entropy_coefficient hdLarge hL)
    (Nat.cast_nonneg ell)
  nlinarith

theorem visible_ambient_square_small_cardinality_expansion_failure
    {N M ell : ℕ} (hN : 0 < N) (hMN : M ≤ N) (hell : 0 < ell)
    (hRows : 3 * (N : ℝ) / 4 ≤ M)
    {d : ℕ} (hdN : d ≤ N) (a : Fin M ↪ Fin N) (p : ℝ≥0) {β : ℝ}
    (hDegree : (d : ℝ) = (N : ℝ) * p) (hd : Real.exp 64 ≤ d)
    (hs : 4 * d * ell ≤ N) (hβOne : β ≤ 1) :
    (finiteUniformMeasure (Fin M → RowSlice N d)).real {x | ∃ S : Finset (Fin M), S.card = ell ∧
      ((matrixUniqueNeighbourhood (visible a x) (Function.Embedding.refl _) β S).card : ℝ) <
        sourceGraphExpansion N d ell} ≤ Real.exp (-(d : ℝ) * ell / 16) := by
  exact visible_small_set_family_expansion_source_range hN hMN hell hRows le_rfl hdN a p hDegree
    hd hs hβOne (Function.Embedding.refl _) id
    (fun _ hT => hT) (fun T hT => by rw [id_eq, bernoulli_unique_inside_rows_identity]; exact hT)

theorem visible_ambient_rectangular_small_cardinality_expansion_failure
    {N M ell : ℕ} (hN : 0 < N) (hMN : M ≤ N) (hell : 0 < ell)
    (hRows : 3 * (N : ℝ) / 4 ≤ M)
    {d : ℕ} (hdN : d ≤ N) (a : Fin (M + 1) ↪ Fin N) (p : ℝ≥0) {β : ℝ}
    (hDegree : (d : ℝ) = (N : ℝ) * p) (hd : Real.exp 64 ≤ d)
    (hs : 4 * d * ell ≤ N) (hβOne : β ≤ 1) :
    (finiteUniformMeasure (Fin M → RowSlice N d)).real {x |
      ∃ S : Finset (Fin (M + 1)), S.card = ell ∧
        ((matrixUniqueNeighbourhood (visible a x) Fin.castSuccEmb β S).card : ℝ) <
          sourceGraphExpansion N d ell} ≤ 2 * Real.exp (-(d : ℝ) * ell / 16) := by
  let E₀ := {x : Fin M → RowSlice N d | ∃ T : Finset (Fin M), T.card = ell ∧
    ((matrixUniqueNeighbourhood (visible a x) Fin.castSuccEmb β
      (T.image Fin.castSucc)).card : ℝ) < sourceGraphExpansion N d ell}
  let E₁ := {x : Fin M → RowSlice N d | ∃ T : Finset (Fin M), T.card = ell - 1 ∧
    ((matrixUniqueNeighbourhood (visible a x) Fin.castSuccEmb β
      (insert (Fin.last M) (T.image Fin.castSucc))).card : ℝ) < sourceGraphExpansion N d ell}
  have h₀ : (finiteUniformMeasure (Fin M → RowSlice N d)).real E₀ ≤ Real.exp (-(d : ℝ) * ell / 16) :=
    visible_small_set_family_expansion_source_range hN hMN hell hRows le_rfl hdN a p hDegree
      hd hs hβOne Fin.castSuccEmb (fun T => T.image Fin.castSucc)
      (fun T hT => (bernoulli_rectangular_image_card T).trans hT)
      (fun T hT => by rw [bernoulli_rectangular_inside_rows_image]; exact hT)
  have h₁ : (finiteUniformMeasure (Fin M → RowSlice N d)).real E₁ ≤ Real.exp (-(d : ℝ) * ell / 16) :=
    visible_small_set_family_expansion_source_range hN hMN hell hRows (Nat.sub_le ell 1) hdN a p hDegree
      hd hs hβOne Fin.castSuccEmb (fun T => insert (Fin.last M) (T.image Fin.castSucc))
      (fun T hT => by rw [bernoulli_rectangular_insert_last_card, hT]; omega)
      (fun T hT => by rw [bernoulli_rectangular_inside_rows_insert_last]; exact hT)
  have hSubset : {x : Fin M → RowSlice N d | ∃ S : Finset (Fin (M + 1)), S.card = ell ∧
      ((matrixUniqueNeighbourhood (visible a x) Fin.castSuccEmb β S).card : ℝ) <
        sourceGraphExpansion N d ell} ⊆ E₀ ∪ E₁ := by
    rintro x ⟨S, hS, hBad⟩
    let T := bernoulliUniqueInsideRows Fin.castSuccEmb S
    have hDecomp := bernoulli_rectangular_column_set_decomposition S
    by_cases hLast : Fin.last M ∈ S
    · rw [if_pos hLast] at hDecomp
      have hTc : T.card = ell - 1 := by
        have h := bernoulli_rectangular_inside_card_of_last_mem S hLast
        dsimp only [T]
        omega
      right
      refine ⟨T, hTc, ?_⟩
      change ((matrixUniqueNeighbourhood (visible a x) Fin.castSuccEmb β
        (insert (Fin.last M) (T.image Fin.castSucc))).card : ℝ) < sourceGraphExpansion N d ell
      dsimp only [T]
      rw [← hDecomp]
      exact hBad
    · rw [if_neg hLast] at hDecomp
      have hTc : T.card = ell := (bernoulli_rectangular_inside_card_of_last_not_mem S hLast).trans hS
      left
      refine ⟨T, hTc, ?_⟩
      change ((matrixUniqueNeighbourhood (visible a x) Fin.castSuccEmb β
        (T.image Fin.castSucc)).card : ℝ) < sourceGraphExpansion N d ell
      dsimp only [T]
      rw [← hDecomp]
      exact hBad
  calc
    _ ≤ (finiteUniformMeasure (Fin M → RowSlice N d)).real (E₀ ∪ E₁) :=
      measureReal_mono hSubset (measure_ne_top _ _)
    _ ≤ (finiteUniformMeasure (Fin M → RowSlice N d)).real E₀ +
        (finiteUniformMeasure (Fin M → RowSlice N d)).real E₁ := measureReal_union_le _ _
    _ ≤ _ := by linarith

end CircularLaw.Divergent
