import CircularLaw.RowSliceOutExpansionSharp

/-!
# Occupied boxes for any fixed grouping into singletons and pairs
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw.Divergent

set_option maxHeartbeats 1000000

theorem box_counting {m n d k u : ℕ} (hmn : m ≤ n)
    (box : Fin n → Fin n) (hex : Finset (Fin n) → Finset (Fin n))
    (hb : ∀ T, (hex T).card ≤ 2 * T.card)
    (hm : ∀ j T, box j ∈ T → j ∈ hex T)
    (hn : 0 < n) (hdn : d ≤ n) (hu : u ≤ n) :
    uniformProbability (fun rows : (Fin m → RowSlice n d) =>
      ∃ S : Finset (Fin m), S.card = k ∧ ((rowSliceOutNeighbours S rows).image box).card ≤ u) ≤
      (2 : ℝ) ^ (d * k) * ((n.choose k : ℝ) * n.choose u * ((u : ℝ) / n) ^ (d * k)) := by
  let A := (Finset.univ : Finset (Fin m)).powersetCard k
  let B := (Finset.univ : Finset (Fin n)).powersetCard u
  let E := fun (S : Finset (Fin m)) (T : Finset (Fin n)) => fun rows : (Fin m → RowSlice n d) => rowSliceOutNeighbours S rows ⊆ hex T
  have hCover : ∀ rows : (Fin m → RowSlice n d),
      (∃ S : Finset (Fin m), S.card = k ∧ ((rowSliceOutNeighbours S rows).image box).card ≤ u) →
      ∃ S ∈ A, ∃ T ∈ B, E S T rows := by
    intro rows h
    obtain ⟨S, hS, hSmall⟩ := h
    obtain ⟨T, hST, hCard⟩ := Finset.exists_superset_card_eq hSmall (by simpa using hu : u ≤ Fintype.card (Fin n))
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩,
      T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hCard⟩, fun j hj => hm j T (hST (Finset.mem_image_of_mem _ hj))⟩
  apply (uniformProbability_mono hCover).trans ((uniformProbability_finset_exists_le A _).trans ?_)
  calc
    _ ≤ ∑ S ∈ A, ∑ T ∈ B, uniformProbability (E S T) := by
      exact Finset.sum_le_sum (fun S _ => uniformProbability_finset_exists_le B (E S))
    _ ≤ ∑ _S ∈ A, ∑ _T ∈ B, (2 : ℝ) ^ (d * k) * ((u : ℝ) / n) ^ (d * k) := by
      apply Finset.sum_le_sum
      intro S hS
      apply Finset.sum_le_sum
      intro T hT
      have hSCard := (Finset.mem_powersetCard.mp hS).2
      have hTCard := (Finset.mem_powersetCard.mp hT).2
      apply (row_slice_out_neighbour_containment_probability hn hdn S (hex T)).trans
      rw [hSCard, ← mul_pow, ← mul_div_assoc]
      apply pow_le_pow_left₀ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (hb T).trans_eq (by rw [hTCard])
    _ ≤ _ := by
      simp only [A, B, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
      have h : (m.choose k : ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_le_choose k hmn
      calc
        _ ≤ n.choose k * ((n.choose u : ℝ) * ((2 : ℝ) ^ (d * k) * ((u : ℝ) / n) ^ (d * k))) :=
          mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring

theorem box_entropy {m n d k u : ℕ} (hmn : m ≤ n)
    (box : Fin n → Fin n) (hex : Finset (Fin n) → Finset (Fin n))
    (hb : ∀ T, (hex T).card ≤ 2 * T.card)
    (hm : ∀ j T, box j ∈ T → j ∈ hex T)
    (hn : 0 < n) (hdn : d ≤ n) (hk : 0 < k) (hkn : k ≤ n) (hu : 0 < u) (hun : u ≤ n) :
    uniformProbability (fun rows : (Fin m → RowSlice n d) =>
      ∃ S : Finset (Fin m), S.card = k ∧ ((rowSliceOutNeighbours S rows).image box).card ≤ u) ≤
      Real.exp ((d : ℝ) * k * Real.log 2 + ((k : ℝ) * (1 + Real.log ((n : ℝ) / k)) + u -
        ((d : ℝ) * k - u) * Real.log ((n : ℝ) / u))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hPower : ((u : ℝ) / n) ^ (d * k) =
      Real.exp ((d : ℝ) * k * Real.log ((u : ℝ) / n)) := by
    rw [show (d : ℝ) * k = ((d * k : ℕ) : ℝ) by push_cast; rfl,
      Real.exp_nat_mul, Real.exp_log (div_pos huR hnR)]
  apply (box_counting hmn box hex hb hm hn hdn hun).trans
  rw [Real.exp_add, show Real.exp ((d : ℝ) * k * Real.log 2) = (2 : ℝ) ^ (d * k) by
    rw [show (d : ℝ) * k = ((d * k : ℕ) : ℝ) by push_cast; rfl, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul (choose_le_exp_entropy hn hk hkn) (choose_le_exp_entropy hn hu hun)
      (Nat.cast_nonneg _) (Real.exp_nonneg _)) (by positivity)).trans_eq
  rw [hPower, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Real.log_div (mul_pos (Real.exp_pos 1) hnR).ne' hkR.ne',
    Real.log_div (mul_pos (Real.exp_pos 1) hnR).ne' huR.ne',
    Real.log_mul (Real.exp_pos 1).ne' hnR.ne', Real.log_exp,
    Real.log_div hnR.ne' hkR.ne', Real.log_div hnR.ne' huR.ne', Real.log_div huR.ne' hnR.ne']
  ring

theorem box_expansion {m n d k : ℕ} (hmn : m ≤ n)
    (box : Fin n → Fin n) (hex : Finset (Fin n) → Finset (Fin n))
    (hb : ∀ T, (hex T).card ≤ 2 * T.card)
    (hm : ∀ j T, box j ∈ T → j ∈ hex T)
    (hn : 0 < n) (hd : 32 ≤ d) (hdn : d ≤ n) (hk : 0 < k) (hkn : k ≤ n)
    (hScale : 128 ≤ Real.log ((n : ℝ) / ((d : ℝ) * k))) :
    uniformProbability (fun rows : (Fin m → RowSlice n d) => ∃ S : Finset (Fin m), S.card = k ∧
      (((rowSliceOutNeighbours S rows).image box).card : ℝ) < (15 / 16 : ℝ) * d * k) ≤
      Real.exp (-(d : ℝ) * k / 16) := by
  let u : ℕ := ⌊(15 / 16 : ℝ) * d * k⌋₊
  have hdR : (32 : ℝ) ≤ d := by exact_mod_cast hd
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hProduct : (32 : ℝ) ≤ (d : ℝ) * k := by nlinarith
  have hUPos : 0 < u := Nat.floor_pos.mpr (by nlinarith only [hProduct])
  have hUSize : (u : ℝ) ≤ (1 - (1 / 16 : ℝ)) * d * k := by
    have h := Nat.floor_le (by positivity : (0 : ℝ) ≤ (15 / 16 : ℝ) * d * k)
    convert h using 1
    norm_num
  have hDPos : 0 < (d : ℝ) * k := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hRatio : 1 ≤ (n : ℝ) / ((d : ℝ) * k) := by
    have h := Real.exp_le_exp.mpr (show (0 : ℝ) ≤ Real.log ((n : ℝ) / ((d : ℝ) * k)) by linarith)
    simpa only [Real.exp_zero, Real.exp_log (div_pos hnR hDPos)] using h
  have hDK : (d : ℝ) * k ≤ n := (one_le_div hDPos).mp hRatio
  have hUN : u ≤ n := by
    have h : (u : ℝ) ≤ n := by nlinarith only [hUSize, hDK, hDPos]
    exact_mod_cast h
  have hCover : ∀ rows : (Fin m → RowSlice n d), (∃ S : Finset (Fin m), S.card = k ∧
      (((rowSliceOutNeighbours S rows).image box).card : ℝ) < (15 / 16 : ℝ) * d * k) →
      ∃ S : Finset (Fin m), S.card = k ∧ ((rowSliceOutNeighbours S rows).image box).card ≤ u := by
    intro rows hBad
    obtain ⟨S, hS, hSmall⟩ := hBad
    refine ⟨S, hS, Nat.le_floor ?_⟩
    exact hSmall.le
  apply (uniformProbability_mono hCover).trans ((box_entropy hmn box hex hb hm hn hdn hk hkn hUPos hUN).trans ?_)
  apply Real.exp_le_exp.mpr
  have h := small_out_neighbour_entropy_gain hn (by omega) hk hUPos
    (by norm_num : (0 : ℝ) < 1 / 16) (by linarith only [hdR] : 2 ≤ (1 / 16 : ℝ) * d) hUSize
    (by norm_num; exact hScale : 8 / (1 / 16 : ℝ) ≤ Real.log ((n : ℝ) / ((d : ℝ) * k)))
  have h₁ := mul_le_mul_of_nonneg_left hScale hDPos.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)) hDPos.le
  nlinarith only [h, h₁, h₂, hDPos]

end CircularLaw.Divergent
