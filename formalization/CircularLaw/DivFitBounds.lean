import CircularLaw.DivCompressionUnion

/-!
# Uniform anti-concentration of all near-kernel vectors with a fixed spread seed
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

theorem fits_right {M B N d s t : ℕ} (hN : 2 ≤ N) (hd : 0 < d) (hdN : d ≤ N)
    (hM : N ≤ 2*M) (a : Fin B ↪ Fin N) (e : Fin M ↪ Fin B)
    (z : ℂ) (hsize : s + t ≤ B) (hsmall : 8 * d * s ≤ N)
    {u δ L : ℝ} (hu : 0 < u) (hδ : 0 ≤ δ) (hδ' : δ ≤ u)
    (hmass : ((d : ℝ) + ‖z‖) * δ ≤ u) (h : CompressionBudget N d s t L) :
    uniformProbability (fun x : Fin M → RowSlice N d =>
      Fits (visible a x) e z Set.univ s t u δ) ≤ 2 * Real.exp (-((d : ℝ) * s) / 32) := by
  refine fits_union (visible a) e z Set.univ ((Fintype.card_le_of_embedding a).trans_eq
    (Fintype.card_fin N)) h ?_
  intro S T hs ht hST
  have hr := compressed_right_fixed hN hd hdN hM a e z S T hST
    (by rwa [hs, ht]) (by rwa [hs]) hu hδ hδ' (r := t) hmass h.nonneg
  rw [hs, ht] at hr
  apply hr.trans (h.absorbed ?_ le_rfl)
  have hrate : 1/8 ≤ binomialHalfRate := by
    unfold binomialHalfRate
    linarith [Real.log_two_lt_d9]
  nlinarith [mul_le_mul_of_nonneg_right hrate (by positivity : 0 ≤ (d : ℝ) * s)]

theorem fits_left {M N d s t : ℕ} (hN : 0 < N) (hMN : M ≤ N)
    (hd : 32 ≤ d) (hdN : d ≤ N) (a : Fin M ↪ Fin N) (z : ℂ)
    (hs : 0 < s) (hsize : 128 ≤ Real.log ((N : ℝ) / ((d : ℝ) * s)))
    (hloss : 4 * (N + 1) ≤ 4 * M + d * s)
    {u δ L D : ℝ} (hu : 0 < u) (hδ : 0 ≤ δ)
    (hD : 0 < D) (hcap : (M : ℝ) * d ≤ ((d : ℝ) * s / 8) * D)
    (hmass : (D + ‖z‖) * δ ≤ u) (h : CompressionBudget N d s t L) :
    uniformProbability (fun x : Fin M → RowSlice N d =>
      Fits (visible a x)ᴴ (Function.Embedding.refl _) z {0} s t u δ) ≤
      2 * Real.exp (-((d : ℝ) * s) / 32) := by
  refine fits_union (fun x => (visible a x)ᴴ) (Function.Embedding.refl _) z {0}
    (by simpa using hMN) h ?_
  intro S T hS hT _
  have hl := compressed_left_fixed hN hMN hd hdN a z S T (by rwa [hS])
    (by rwa [hS]) (by rwa [hS]) hu hδ (r := t) hD (by rwa [hS]) hmass h.nonneg
  rw [hS, hT] at hl
  exact hl.trans (h.absorbed (by linarith) (by linarith [show 0 ≤ (d : ℝ) * s by positivity]))

end Divergent

end CircularLaw
