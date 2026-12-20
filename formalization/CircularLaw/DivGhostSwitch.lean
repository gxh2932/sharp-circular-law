import CircularLaw.DivGhostPrediction

/-!
# Predicting swaps on the union of two samples
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {s k : ℕ} {α : Type*}

abbrev DrawPair (s : ℕ) (α : Type*) := (Fin s → α) × (Fin s → α)

def rowFlip (ω : Fin s → Bool) (x : DrawPair s α) : DrawPair s α :=
  (fun i => if ω i then x.2 i else x.1 i,
   fun i => if ω i then x.1 i else x.2 i)

def rowFlipEquiv (ω : Fin s → Bool) : Equiv.Perm (DrawPair s α) :=
  Function.Involutive.toPerm (rowFlip ω) (by
    intro x
    apply Prod.ext <;> funext i <;> cases he : ω i <;> simp [rowFlip,he])

def footprint (b : α → Prop) (x : DrawPair s α) := drawSet b x.1 ∪ drawSet b x.2

theorem flip_second (b : α → Prop) (ω : Fin s → Bool) (x : DrawPair s α) :
    drawSet b (rowFlip ω x).2 ⊆ footprint b x := by
  intro i hi
  cases he : ω i <;> simp [rowFlip,mem_draw,he,footprint] at hi ⊢ <;> tauto

theorem flip_errors (b : α → Prop) (ω : Fin s → Bool) (x : DrawPair s α) (T : Finset (Fin s)) :
    (T ∩ footprint b x).filter (fun i => ω i ≠ decide (b (x.1 i))) ⊆
      T ∩ drawSet b (rowFlip ω x).1 := by
  intro i hi
  cases he : ω i <;> simp [rowFlip,mem_draw,he,footprint] at hi ⊢ <;> tauto

def ghostBad (b : α → Prop) (U : Submodule ℂ (EuclideanSpace ℂ (Fin s))) (r : ℝ)
    (k : ℕ) (x : DrawPair s α) :=
  ∃ v ∈ U, (region v r ∩ drawSet b x.1).card < k ∧
    testSize k ≤ ((region v r ∩ drawSet b x.2).card : ℝ)

theorem ghost_predict (b : α → Prop) (U : Submodule ℂ (EuclideanSpace ℂ (Fin s)))
    (r : ℝ) (hU : Module.finrank ℂ U ≤ jump * k) (hk : 0 < k)
    (x : DrawPair s α) (hx : ((footprint b x).card:ℝ) ≤ unionCap k) :
    uniformProbability (fun ω : Fin s → Bool => ghostBad b U r k (rowFlipEquiv ω x)) ≤ tiny := by
  let S := footprint b x
  have hl : (0:ℝ) ≤ 1024 := by norm_num
  let f := fun _ : Finset (Fin s) => fun i => decide (b (x.1 i))
  have he := prediction_bound (boxPatterns S (feature U) r) S id f
    (box_bound S (feature U) r hl) hl (m := testSize k) (r := k)
  refine (uniformProbability_mono ?_).trans (he.trans (ghost_entropy U hU hk S hx))
  intro ω hω
  change ghostBad b U r k (rowFlip ω x) at hω
  obtain ⟨v,hv,h₁,h₂⟩ := hω
  refine ⟨region v r ∩ S, region_pattern U hv r S, Finset.inter_subset_right, ?_, ?_⟩
  · exact h₂.trans (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.inter_subset_inter (Finset.Subset.refl _) (flip_second b ω x))))
  exact Nat.cast_le.mpr ((Finset.card_le_card (flip_errors b ω x _)).trans h₁.le)

end Divergent

end CircularLaw
