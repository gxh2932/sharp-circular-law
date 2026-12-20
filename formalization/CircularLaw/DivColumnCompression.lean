import CircularLaw.DivColumnSwitch

/-!
# A fixed small support cannot capture near-kernel vectors of the adjoint
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

theorem compressed_left_fixed {N M d : ℕ} (hN : 0 < N) (hMN : M ≤ N)
    (hd : 32 ≤ d) (hdN : d ≤ N) (a : Fin M ↪ Fin N) (z : ℂ)
    (S T : Finset (Fin M)) (hs : 0 < S.card)
    (hsize : 128 ≤ Real.log ((N : ℝ) / ((d : ℝ) * S.card)))
    (hloss : 4 * (N + 1) ≤ 4 * M + d * S.card)
    {u δ r L D : ℝ} (hu : 0 < u) (hδ : 0 ≤ δ)
    (hD : 0 < D) (hcap : (M : ℝ) * d ≤ ((d : ℝ) * S.card / 8) * D)
    (hmass : (D + ‖z‖) * δ ≤ u) (hL : 0 ≤ L) :
    uniformProbability (fun x : Fin M → RowSlice N d =>
      Compressed (visible a x)ᴴ (Function.Embedding.refl _) z {0} S T u δ r) ≤
      Real.exp (-(d : ℝ) * S.card / 16) +
      Real.exp (predictionCost N T.card ((d : ℝ) * S.card / 2) r L) := by
  letI : Nonempty (RowSlice N d) := rowSlice_nonempty hdN
  obtain ⟨P⟩ := has_pairing M
  let Bad := fun x : Fin M → RowSlice N d =>
    (((rowSliceOutNeighbours S x).image (P.box a)).card : ℝ) < 15 / 16 * (d : ℝ) * S.card
  have hb : uniformProbability Bad ≤ Real.exp (-(d : ℝ) * S.card / 16) := by
    have hsn : S.card ≤ N := (Finset.card_le_univ _).trans (by simpa using hMN)
    let ext := fun T : Finset (Fin N) => T ∪ T.map (P.p.viaEmbedding a).symm.toEmbedding
    have he (T : Finset (Fin N)) : (ext T).card ≤ 2 * T.card := by
      apply (Finset.card_union_le _ _).trans
      rw [Finset.card_map, two_mul]
    have h := box_expansion hMN (P.box a) ext he (P.box_pullback a) hN hd hdN hs hsn hsize
    exact (uniformProbability_mono (fun _ hbad => ⟨S, rfl, hbad⟩)).trans h
  let σ := fun ω : Fin M → Bool => switchRows (d := d) a (P.byPairs S ω)
  have hn : (Fintype.card (Fin M) : ℝ) ≤ N := by rw [Fintype.card_fin]; exact_mod_cast hMN
  refine (switched_compressed_probability (fun x => (visible a x)ᴴ) σ
    (Function.Embedding.refl _) z {0} S T Bad hu hδ hn hL
    (m := (d : ℝ) * S.card / 2) ?_).trans (add_le_add hb le_rfl)
  intro x hx
  refine ⟨_, P.many_pairs a x S hD hcap hloss (le_of_not_gt hx), ?_⟩
  intro j hj
  obtain ⟨hpair, hheavy⟩ := Finset.mem_sdiff.mp hj
  constructor
  · have ht : matrixRowL1Mass (visible a x)ᴴ j ≤ D := by
      by_contra! h
      exact hheavy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact (mul_le_mul_of_nonneg_right (add_le_add ht le_rfl) hδ).trans hmass
  · rintro ω v ⟨w, hw, hlarge, -⟩
    have hw' : w = 0 := hw
    subst w
    simp only [sub_zero] at hlarge
    exact P.paired_difference a x S hpair ω v hu hlarge

end Divergent

end CircularLaw
