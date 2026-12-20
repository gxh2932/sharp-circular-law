import CircularLaw.DivRowSwitch

/-!
# A fixed small support cannot capture near-kernel vectors on the right
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {M B N d : ℕ}

theorem repeated_event_lower {α : Type*} [Fintype α] [Nonempty α]
    (E : α → Prop) {t : ℝ} (h : t ≤ (M : ℝ) * uniformProbability E) :
    uniformProbability (fun x : Fin M → α =>
      (((Finset.univ.filter (fun i => E (x i))).card : ℝ)) < t/2) ≤
        Real.exp (-binomialHalfRate * t) := by
  have hi := independent_lower_tail_half (α := fun _ : Fin M => α) (fun _ => E)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hi
  apply (uniformProbability_mono ?_).trans (hi.trans ?_)
  · intro x hx
    exact lt_of_lt_of_le hx (div_le_div_of_nonneg_right h (by norm_num))
  · exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr binomialHalfRate_pos.le))

theorem compressed_right_fixed (hN : 2 ≤ N) (hd : 0 < d) (hdN : d ≤ N)
    (hM : N ≤ 2*M) (a : Fin B ↪ Fin N) (e : Fin M ↪ Fin B)
    (z : ℂ) (S T : Finset (Fin B)) (hST : S ⊆ T) (hsize : S.card + T.card ≤ B)
    (hsmall : 8 * d * S.card ≤ N)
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
    have hprob := small_set_unique_witness_probability hN hd hdN J J
      (Finset.Subset.refl _) (by rw [hJ]; nlinarith)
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

end Divergent

end CircularLaw
