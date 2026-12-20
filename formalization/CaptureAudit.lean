import CircularLaw.DivCapture
import CircularLaw.IndependentUpperTail

/-!
Adversarial check of Lemma 8.2. This file adapts the entropy and switching
arguments in DivGhostPrediction, DivGhostSwitch and DivCapture. The union
of two samples is now controlled by the exponential moment of each sample.
The internal sample sizes are those of the existing Lean construction.
-/
noncomputable section
open Classical Filter MeasureTheory CircularLaw CircularLaw.Divergent
open scoped Topology BigOperators

namespace CaptureAudit
variable {s k N : ℕ} {α : Type*} [Fintype α] [Nonempty α]

def expCost (k : ℕ) : ℝ := Real.exp (-(10 : ℝ)^21 * k)

theorem single {b : α → Prop} (h : DrawReady b N k) (hs : s ≤ N) :
    uniformProbability (fun x : Fin s → α => unionCap k / 2 < ((drawSet b x).card : ℝ)) ≤
      expCost k := by
  let E : Fin s → α → Prop := fun _ => b
  have ht := independent_upper_tail_laplace (α := fun _ : Fin s => α) E
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le (unionCap k / 2)
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at ht
  have he : (∑ i, uniformProbability (E i)) ≤ 2 * intensity * k := by
    simp only [E,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (uniformProbability_nonneg _)).trans h.upper
  refine ht.trans (Real.exp_le_exp.mpr ?_)
  have hc : 0 ≤ unionCap k / 2 := by
    have := intensity_pos
    unfold unionCap
    positivity
  have hl := mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) hc
  have hi : (10:ℝ)^24 ≤ intensity := by
    rw [← intensity_exact]
    exact mul_le_of_le_one_right intensity_pos.le beta_le_one
  have hm := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) k)
  unfold unionCap at hl ⊢
  linarith only [hl,he,hm,Nat.cast_nonneg (α := ℝ) k]

theorem pair_size {b : α → Prop} (h : DrawReady b N k) (hs : s ≤ N) :
    uniformProbability (fun x : DrawPair s α => unionCap k < ((footprint b x).card : ℝ))
      ≤ 2 * expCost k := by
  let E := fun x : Fin s → α => unionCap k / 2 < ((drawSet b x).card : ℝ)
  have hl : uniformProbability (fun x : DrawPair s α => E x.1) ≤ expCost k := by
    rw [uniformProbability_prod_fubini]
    change finiteMean (fun _ : Fin s → α => uniformProbability E) ≤ expCost k
    rw [finiteMean_const]
    exact single h hs
  have hr : uniformProbability (fun x : DrawPair s α => E x.2) ≤ expCost k :=
    (uniformProbability_reindex (Equiv.prodComm (Fin s → α) (Fin s → α))
      (fun x => E x.1)).trans_le hl
  rw [two_mul]
  refine (uniformProbability_mono ?_).trans ((uniformProbability_or_le _ _).trans (add_le_add hl hr))
  intro x hx
  have hu : ((footprint b x).card : ℝ) ≤
      ((drawSet b x.1).card : ℝ) + (drawSet b x.2).card := by
    unfold footprint
    exact_mod_cast Finset.card_union_le _ _
  change E x.1 ∨ E x.2
  unfold E
  by_contra! hf
  linarith only [hx,hu,hf.1,hf.2]

theorem entropy (U : Submodule ℂ (EuclideanSpace ℂ (Fin s)))
    (hU : Module.finrank ℂ U ≤ jump * k)
    (S : Finset (Fin s)) (hS : (S.card : ℝ) ≤ unionCap k) :
    Real.exp (4 * Real.exp (-1024) * S.card + 1024 * Module.finrank ℝ U +
      (Real.exp (-1024) * S.card + 1024 * k) - (testSize k-k) * Real.log 2) ≤ expCost k := by
  have he : Module.finrank ℝ U = 2 * Module.finrank ℂ U := by
    rw [← Module.finrank_mul_finrank ℝ ℂ U,Complex.finrank_real_complex]
  have hdim : (Module.finrank ℝ U:ℝ) ≤ 2*1000000000000*k := by
    rw [he]
    unfold jump at hU
    exact_mod_cast (show 2 * Module.finrank ℂ U ≤ 2 * 1000000000000 * k by omega)
  have h₁ := mul_le_mul_of_nonneg_left hS (Real.exp_pos (-1024)).le
  have h₂ := mul_le_mul_of_nonneg_right exp_box_small (Nat.cast_nonneg (α := ℝ) k)
  have h₃ := mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) k)
  apply Real.exp_le_exp.mpr
  unfold unionCap at h₁
  unfold testSize
  linarith only [h₁,h₂,h₃,hdim,Nat.cast_nonneg (α := ℝ) k]

omit [Fintype α] [Nonempty α] in
theorem predict (b : α → Prop) (U : Submodule ℂ (EuclideanSpace ℂ (Fin s)))
    (r : ℝ) (hU : Module.finrank ℂ U ≤ jump * k)
    (x : DrawPair s α) (hx : ((footprint b x).card:ℝ) ≤ unionCap k) :
    uniformProbability (fun ω : Fin s → Bool => ghostBad b U r k (rowFlipEquiv ω x)) ≤ expCost k := by
  let S := footprint b x
  have hl : (0:ℝ) ≤ 1024 := by norm_num
  let f := fun _ : Finset (Fin s) => fun i => decide (b (x.1 i))
  have he := prediction_bound (boxPatterns S (feature U) r) S id f
    (box_bound S (feature U) r hl) hl (m := testSize k) (r := k)
  refine (uniformProbability_mono ?_).trans (he.trans (entropy U hU S hx))
  intro ω hω
  change ghostBad b U r k (rowFlip ω x) at hω
  obtain ⟨v,hv,h₁,h₂⟩ := hω
  refine ⟨region v r ∩ S, region_pattern U hv r S, Finset.inter_subset_right, ?_, ?_⟩
  · exact h₂.trans (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.inter_subset_inter (Finset.Subset.refl _) (flip_second b ω x))))
  exact Nat.cast_le.mpr ((Finset.card_le_card (flip_errors b ω x _)).trans h₁.le)

theorem capture {b : α → Prop} (h : DrawReady b N k)
    (hs : s ≤ N) (U : Submodule ℂ (EuclideanSpace ℂ (Fin s)))
    (hU : Module.finrank ℂ U ≤ jump*k) (r : ℝ) :
    uniformProbability (fun x : Fin s → α => ¬Captures U r N k (drawSet b x)) ≤ 6 * expCost k := by
  have he : uniformProbability (ghostBad b U r k) ≤ 2 * expCost k + expCost k := by
    refine (switching_bound rowFlipEquiv _ (fun x => unionCap k < ((footprint b x).card:ℝ))
      (Real.exp_pos _).le ?_).trans (add_le_add_left (pair_size h hs) _)
    exact fun x hx => predict b U r hU x (le_of_not_gt hx)
  let G := fun x y : Fin s → α => ghostBad b U r k (x,y)
  have hh (x : Fin s → α) (hx : ¬Captures U r N k (drawSet b x)) :
      1/2 ≤ uniformProbability (G x) := by
    unfold Captures at hx
    push Not at hx
    obtain ⟨v,hv,hT,hsmall⟩ := hx
    exact (h.ghost_count _ hT).trans (uniformProbability_mono
      (fun _ hy => ⟨v,hv,hsmall,hy⟩))
  rw [uniformProbability_prod_fubini] at he
  have hu := (prob_trial G hh).trans he
  linarith only [hu]

#print axioms capture
end CaptureAudit
