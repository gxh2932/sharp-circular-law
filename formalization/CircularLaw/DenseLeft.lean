import CircularLaw.DenseRight
import CircularLaw.DivBaseProjection
import CircularLaw.FiniteUniformEmbeddingRestriction
import CircularLaw.PairedSliceSampling

/-!
# A single resampled row provides d independent column tests
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

variable {N d : ℕ}

def label (e : Fin d ⊕ Fin d ↪ Fin N) : Fin d ↪ Fin N :=
  Function.Embedding.inr.trans e

theorem paired_right (e : Fin d ⊕ Fin d ↪ Fin N) (ω : Fin d → Bool) (j : Fin d) :
    rowEntry (pairedSlice e ω) (label e j) = if ω j then 1 else 0 := by
  have h : label e j ∈ (pairedSlice e ω).val ↔ ω j = true := by
    rw [pairedSlice, sliceOfEmbedding, Finset.mem_map]
    constructor
    · rintro ⟨k, _, hk⟩
      have he := e.injective (show e (pairedChoiceEmbedding ω k) = e (Sum.inr j) from hk)
      rw [paired_choice_embedding_apply] at he
      split at he
      · cases he
        assumption
      · contradiction
    · intro hj
      refine ⟨j, Finset.mem_univ _, ?_⟩
      change e (pairedChoiceEmbedding ω j) = e (Sum.inr j)
      rw [paired_choice_embedding_apply, if_pos hj]
  simp only [rowEntry, h]

def changed (x : RowSliceMatrix N d) (i : Fin N) (e : Fin d ⊕ Fin d ↪ Fin N)
    (ω : Fin N → Bool) : Matrix (Fin N) (Fin N) ℂ :=
  (visible (Function.Embedding.refl _) (Function.update x i
    (pairedSlice e (fun j => ω (label e j)))))ᴴ

theorem changed_difference (x : RowSliceMatrix N d) (i : Fin N) (e : Fin d ⊕ Fin d ↪ Fin N)
    (ω : Fin N → Bool) (j : Fin d) (v : EuclideanSpace ℂ (Fin N)) :
    (changed x i e (fun _ => false)).toEuclideanLin v (label e j) -
      (changed x i e ω).toEuclideanLin v (label e j) = if ω (label e j) then -v i else 0 := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, changed, Matrix.conjTranspose_apply,
    visible, Matrix.of_apply, Function.Embedding.refl_apply, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · cases h : ω (label e j) <;> simp [paired_right, h]
  · intro k _ hk
    simp [Function.update_of_ne hk]
  · simp

theorem left_testable (x : RowSliceMatrix N d) (i : Fin N) (e : Fin d ⊕ Fin d ↪ Fin N)
    (T : Finset (Fin N)) (z : ℂ) {u δ : ℝ} (hu : 0 < u) (hδ : 0 ≤ δ)
    (hmass : ((N : ℝ) + ‖z‖) * δ ≤ u) :
    Testable (changed x i e (fun _ => false)) (changed x i e) (Finset.univ.map (label e))
      z {0} {i} T u δ := by
  intro k hk
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) hδ) hmass
    unfold matrixRowL1Mass
    apply (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) ?_).trans_eq
    · simp
    · intro k _
      simp only [changed, Matrix.conjTranspose_apply, norm_star, visible, Matrix.of_apply, rowEntry]
      split <;> simp
  · rintro ω v ⟨w, hw, h, _⟩
    obtain rfl : w = 0 := hw
    have hv := h i (by simp)
    rw [sub_zero] at hv
    have he := changed_difference x i e ω j v
    split <;> rename_i hω
    · rw [if_pos hω] at he
      refine le_trans ?_ (congrArg (fun x : ℂ => ‖x‖) he).symm.le
      rw [norm_neg]
      linarith
    · rw [if_neg hω] at he
      exact sub_eq_zero.mp he

theorem singleton_fits_left {t : ℕ} (hsize : 2 * d ≤ N) (z : ℂ)
    {u δ L : ℝ} (hu : 0 < u) (hδ : 0 ≤ δ)
    (hmass : ((N : ℝ) + ‖z‖) * δ ≤ u) (h : CompressionBudget N d 1 t L) :
    uniformProbability (fun x : RowSliceMatrix N d =>
      Fits (visible (Function.Embedding.refl _) x)ᴴ (Function.Embedding.refl _)
        z {0} 1 t u δ) ≤ 2 * Real.exp (-((d : ℝ) * (1 : ℕ)) / 32) := by
  letI : Nonempty (RowSlice N d) := rowSlice_nonempty (by omega)
  letI : Nonempty (Fin d ⊕ Fin d ↪ Fin N) := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_sum, Fintype.card_fin, two_mul] using hsize)
  refine fits_union (fun x : RowSliceMatrix N d => (visible (Function.Embedding.refl _) x)ᴴ)
    (Function.Embedding.refl _) z {0} (Fintype.card_fin N).le h ?_
  intro S T hs ht _
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
  apply probability_resample_bound i
  intro x
  rw [uniform_paired_slice_conditioning hsize]
  refine (finiteMean_mono (g := fun _ => _) ?_).trans_eq (finiteMean_const _)
  intro e
  refine le_trans (uniformProbability_pi_embedding_restrict (label e) _).ge ?_
  have hI : ((Finset.univ.map (label e)).card : ℝ) = d := by simp
  have hq := compressed_probability _ _ (Function.Embedding.refl _) z _ _ _ _
    (r := t) hu hδ hI.ge (hI.le.trans (Nat.cast_le.mpr (show d ≤ N by omega))) h.nonneg
    (left_testable x i e T z hu hδ hmass)
  rw [ht] at hq
  exact hq.trans ((le_add_of_nonneg_left (Real.exp_pos _).le).trans
    (h.absorbed le_rfl (by simp; linarith [(Nat.cast_nonneg (α := ℝ) d)])))

end Dense

end CircularLaw
