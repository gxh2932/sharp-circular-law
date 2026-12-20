import CircularLaw.DivCenterRows

/-!
# A seed of large coordinates forces deviations from every complex center
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {ι : Type*} [Fintype ι] {M B N d s t : ℕ}

def deviations (v : EuclideanSpace ℂ ι) (w : ℂ) (r : ℝ) : Finset ι :=
  Finset.univ.filter fun i => r ≤ ‖v i - w‖

theorem deviations_zero (v : EuclideanSpace ℂ ι) (r : ℝ) :
    deviations v 0 r = coordinateSpreadSet v r := by
  simp [deviations, coordinateSpreadSet]

theorem far_center (a : Fin B ↪ Fin N) (e : Fin M ↪ Fin B)
    (x : Fin M → RowSlice N d) (v : EuclideanSpace ℂ (Fin B)) (z w : ℂ)
    (hd : 512 ≤ d) (hM : 3 * N ≤ 4 * M) (ht : 8 * t ≤ N)
    (hB : 512 * (N-B) ≤ N)
    (hCol : MatrixColumnDegreeBudget (visible (Function.Embedding.refl _) x) 8 N d)
    (S : Finset (Fin B)) (hs : 128 * d * S.card ≤ N)
    (hl : Real.log ((N : ℝ) / S.card) ≤ d)
    {u : ℝ} (hu : 0 < u) (hz : 16 * ‖z‖ ≤ d) (hw : 36*u ≤ ‖w‖)
    (hN : 0 < N) (h : ∀ j ∉ S, ‖v j - w‖ ≤ 9*u)
    (hres : ‖(diagonalEmbeddedShift (visible a x) e z).toEuclideanLin v‖ ^ 2 ≤ (t : ℝ) * u ^ 2) :
    False := by
  let Y := (diagonalEmbeddedShift (visible a x) e z).toEuclideanLin v
  let I := coordinateSpreadSet Y u
  let J := bernoulliUniqueInsideRows e S
  have hI : I.card ≤ t := by
    exact_mod_cast le_of_mul_le_mul_right
      ((coordinate_spread_set_energy_lower Y hu.le).trans hres) (by positivity)
  have hcover : (Finset.univ : Finset (Fin M)) ⊆ shortRows a x ∪ touched a x S ∪ J ∪ I := by
    intro i _
    by_cases h1 : i ∈ shortRows a x
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
    by_cases h2 : i ∈ touched a x S
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h2))
    by_cases h3 : e i ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (show i ∈ J by simp [J, bernoulliUniqueInsideRows, h3]))
    have hlen : d ≤ 2 * (visibleSupport a (x i)).card := by
      exact le_of_not_gt (fun hh => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
    have hlenR : (d : ℝ) ≤ 2 * (visibleSupport a (x i)).card := by exact_mod_cast hlen
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    dsimp only [Y]
    erw [shifted_entry (visible a x) e z v i, visible_sum a x v i]
    have hdR : 512 ≤ (d : ℝ) := by exact_mod_cast hd
    exact center_image_lower _ _ v z w hu (by linarith) (by linarith) hw (h _ h3)
      (fun j hj => h _ (untouched a x S h2 j hj))
  have hc := Finset.card_le_card hcover
  rw [Finset.card_univ, Fintype.card_fin] at hc
  have h1 := Finset.card_union_le (shortRows a x ∪ touched a x S ∪ J) I
  have h2 := Finset.card_union_le (shortRows a x ∪ touched a x S) J
  have h3 := Finset.card_union_le (shortRows a x) (touched a x S)
  have h4 := short_rows_bound a x hN hd hB hCol
  have h5 := touched_bound a x S (visible_restrict_budget a x hCol) hs hl
  have h6 : J.card ≤ S.card := bernoulli_unique_inside_rows_card_le e S
  have h7 : 8 * S.card ≤ N := by nlinarith
  omega

theorem center_seed (a : Fin B ↪ Fin N) (e : Fin M ↪ Fin B)
    (x : Fin M → RowSlice N d) (v : EuclideanSpace ℂ (Fin B)) (z w : ℂ)
    (hd : 512 ≤ d) (hM : 3 * N ≤ 4 * M) (ht : 8 * t ≤ N)
    (hB : 512 * (N-B) ≤ N)
    (hCol : MatrixColumnDegreeBudget (visible (Function.Embedding.refl _) x) 8 N d)
    (hs : 128 * d * s ≤ N) (hl : Real.log ((N : ℝ) / s) ≤ d)
    {u : ℝ} (hu : 0 < u) (hz : 16 * ‖z‖ ≤ d) (hN : 0 < N)
    (hseed : s ≤ (coordinateSpreadSet v (45*u)).card)
    (hres : ‖(diagonalEmbeddedShift (visible a x) e z).toEuclideanLin v‖ ^ 2 ≤ (t : ℝ) * u ^ 2) :
    s ≤ (deviations v w (9*u)).card := by
  by_cases hw : ‖w‖ ≤ 36*u
  · apply hseed.trans
    apply Finset.card_le_card
    intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have htri := norm_sub_le_norm_sub_add_norm_sub (v i) w 0
    simp only [sub_zero] at htri
    linarith
  by_contra! h
  have hsB := hseed.trans (Finset.card_le_univ _)
  obtain ⟨S, hS, hc⟩ := Finset.exists_superset_card_eq h.le hsB
  apply far_center a e x v z w hd hM ht hB hCol S (by rwa [hc]) (by rwa [hc])
    hu hz (le_of_not_ge hw) hN _ hres
  intro j hj
  exact le_of_not_gt (fun hh => hj (hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.le⟩)))

end Divergent

end CircularLaw
