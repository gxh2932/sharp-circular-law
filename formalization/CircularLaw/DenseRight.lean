import CircularLaw.DivFitBounds

/-!
# A singleton seed on the right up to half density
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

variable {M B N d : ℕ}

theorem singleton_right_fixed (hN : 2 ≤ N) (hd : 0 < d) (hdN : d ≤ N)
    (hM : N ≤ 2*M) (a : Fin B ↪ Fin N) (e : Fin M ↪ Fin B)
    (z : ℂ) (S T : Finset (Fin B)) (hST : S ⊆ T) (hsize : S.card + T.card ≤ B)
    (hsmall : S.card = 1 ∧ 2 * d ≤ N)
    {u δ r L : ℝ} (hu : 0 < u) (hδ : 0 ≤ δ) (hδ' : δ ≤ u)
    (hmass : ((d : ℝ) + ‖z‖) * δ ≤ u) (hL : 0 ≤ L) :
    uniformProbability (fun x : Fin M → RowSlice N d =>
      Compressed (visible a x) e z Set.univ S T u δ r) ≤
      Real.exp (-binomialHalfRate * ((d : ℝ) * S.card / 2)) +
      Real.exp (predictionCost N T.card ((d : ℝ) * S.card / 4) r L) := by
  letI : Nonempty (RowSlice N d) := rowSlice_nonempty hdN
  obtain ⟨U, hSU, hdis⟩ := exists_match (S := S) (T := T) (by simpa using hsize)
  have hd' : Disjoint S U := hdis.mono_left hST
  obtain ⟨p, hp, hS, hU, hO⟩ := matched_permutation S U hd' hSU
  let J := (S ∪ U).map a
  have hJ : J.card = 2 * S.card := by
    rw [Finset.card_map, Finset.card_union_of_disjoint hd', ← hSU, two_mul]
  let E : RowSlice N d → Prop := uniqueRowWitness J J
  let I := fun x : Fin M → RowSlice N d => Finset.univ.filter (fun i => E (x i))
  let Bad := fun x => ((I x).card : ℝ) < (d : ℝ) * S.card / 4
  have hbad : uniformProbability Bad ≤
      Real.exp (-binomialHalfRate * ((d : ℝ) * S.card / 2)) := by
    have hprob : (d : ℝ) * J.card / (2 * N) ≤ uniformProbability E := by
      apply le_trans _ (unique_row_witness_probability_lower hN hd hdN J J
        (Finset.Subset.refl _))
      have hdR : 2 * (d : ℝ) ≤ N := by exact_mod_cast hsmall.2
      have hNR : 2 ≤ (N : ℝ) := by exact_mod_cast hN
      have hJJ : (J.card : ℝ) = 2 := by rw [hJ, hsmall.1]; norm_num
      rw [hJJ, show (d : ℝ) * 2 / (2 * N) = (d : ℝ) * 2 / N * (1/2) by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hr : ((d : ℝ) - 1) * (2 - 1) / ((N : ℝ) - 1) ≤ 1/2 :=
        (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith
    rw [hJ, Nat.cast_mul, Nat.cast_ofNat] at hprob
    have hmean : (d : ℝ) * S.card / 2 ≤ (M : ℝ) * uniformProbability E := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hprob (Nat.cast_nonneg M))
      have hMR : (N : ℝ) ≤ 2 * M := by exact_mod_cast hM
      have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hMR (by positivity : 0 ≤ (d : ℝ) * S.card)]
    have h := repeated_event_lower E hmean
    rw [div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
    exact h
  have hn : (Fintype.card (Fin M) : ℝ) ≤ N := by
    exact_mod_cast (Fintype.card_le_of_embedding (e.trans a)).trans_eq (Fintype.card_fin N)
  let σ := fun ω : Fin M → Bool => switchRows (d := d) a (byRow p ω)
  refine (switched_compressed_probability (visible a) σ e z Set.univ S T Bad hu hδ hn
    hL (m := (d : ℝ) * S.card / 4) ?_).trans (add_le_add hbad le_rfl)
  intro x hx
  refine ⟨I x, le_of_not_gt hx, fun i hi => ⟨?_, ?_⟩⟩
  · rw [visible_mass]
    exact (mul_le_mul_of_nonneg_right
      (add_le_add (Nat.cast_le.mpr (visible_card a (x i))) le_rfl) hδ).trans hmass
  · rintro ω v ⟨w, _, hw, hw'⟩
    have hh := switched_row_difference a x p hp ω v i
    split <;> rename_i hω
    · rw [if_pos hω] at hh
      refine le_trans ?_ (congrArg (fun z : ℂ => ‖z‖) hh).symm.le
      exact single_pair_difference a (x i) p S U hS hU hO (Finset.mem_filter.mp hi).2
        v w hw (fun j hj => (hw' j (fun h => Finset.disjoint_left.mp hdis h hj)).trans hδ')
    · rw [if_neg hω] at hh
      exact sub_eq_zero.mp hh

theorem singleton_fits_right {M B N d s t : ℕ} (hN : 2 ≤ N) (hd : 0 < d) (hdN : d ≤ N)
    (hM : N ≤ 2*M) (a : Fin B ↪ Fin N) (e : Fin M ↪ Fin B)
    (z : ℂ) (hsize : s + t ≤ B) (hsmall : s = 1 ∧ 2 * d ≤ N)
    {u δ L : ℝ} (hu : 0 < u) (hδ : 0 ≤ δ) (hδ' : δ ≤ u)
    (hmass : ((d : ℝ) + ‖z‖) * δ ≤ u) (h : CompressionBudget N d s t L) :
    uniformProbability (fun x : Fin M → RowSlice N d =>
      Fits (visible a x) e z Set.univ s t u δ) ≤ 2 * Real.exp (-((d : ℝ) * s) / 32) := by
  refine fits_union (visible a) e z Set.univ ((Fintype.card_le_of_embedding a).trans_eq
    (Fintype.card_fin N)) h ?_
  intro S T hs ht hST
  have hr := singleton_right_fixed hN hd hdN hM a e z S T hST
    (by rwa [hs, ht]) (by rwa [hs]) hu hδ hδ' (r := t) hmass h.nonneg
  rw [hs, ht] at hr
  apply hr.trans (h.absorbed ?_ le_rfl)
  have hrate : 1/8 ≤ binomialHalfRate := by
    unfold binomialHalfRate
    linarith [Real.log_two_lt_d9]
  nlinarith [mul_le_mul_of_nonneg_right hrate (by positivity : 0 ≤ (d : ℝ) * s)]

end Dense

end CircularLaw
