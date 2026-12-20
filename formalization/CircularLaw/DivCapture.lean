import CircularLaw.DivGhostSwitch

/-!
# Simultaneous sampling throughout a small complex subspace
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {s k N : ℕ} {α : Type*} [Fintype α] [Nonempty α]

def Captures (U : Submodule ℂ (EuclideanSpace ℂ (Fin s))) (r : ℝ)
    (N k : ℕ) (I : Finset (Fin s)) :=
  ∀ v ∈ U, beta*N/2 ≤ (region v r).card → k ≤ (region v r ∩ I).card

theorem DrawReady.capture {b : α → Prop} (h : DrawReady b N k)
    (hs : s ≤ N) (U : Submodule ℂ (EuclideanSpace ℂ (Fin s)))
    (hU : Module.finrank ℂ U ≤ jump*k) (r : ℝ) :
    uniformProbability (fun x : Fin s → α => ¬Captures U r N k (drawSet b x)) ≤ 4*tiny := by
  have he : uniformProbability (ghostBad b U r k) ≤ tiny + tiny := by
    refine (switching_bound rowFlipEquiv _ (fun x => unionCap k < ((footprint b x).card:ℝ))
      tiny_pos.le ?_).trans (add_le_add_left (h.pair_size hs) _)
    exact fun x hx => ghost_predict b U r hU h.rank x (le_of_not_gt hx)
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

end Divergent

end CircularLaw
