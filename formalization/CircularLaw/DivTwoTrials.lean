import CircularLaw.DivSignMass

/-!
# Double counting independent finite trials
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem prob_swap (G : X → Y → Prop) :
    finiteMean (fun x => uniformProbability (G x)) =
      finiteMean (fun y => uniformProbability (fun x => G x y)) := by
  simp only [← finiteMean_indicator]
  exact finiteMean_nested_comm _

theorem prob_average [Nonempty X] {f : X → ℝ} {b : ℝ}
    (h : ∀ x, f x ≤ b) : finiteMean f ≤ b :=
  (finiteMean_mono h).trans_eq (finiteMean_const b)

theorem prob_trial {E : X → Prop} (G : X → Y → Prop) {p : ℝ}
    (hg : ∀ x, E x → p ≤ uniformProbability (G x)) :
    p * uniformProbability E ≤ finiteMean (fun y => uniformProbability (fun x => G x y)) := by
  rw [← prob_swap,← finiteMean_indicator E,← finiteMean_const_mul]
  apply finiteMean_mono
  intro x
  by_cases h : E x
  · simpa [h] using hg x h
  simpa [h] using uniformProbability_nonneg (G x)

theorem prob_remove (E F : X → Prop) :
    uniformProbability E ≤
      uniformProbability (fun x => E x ∧ F x) + uniformProbability (fun x => ¬F x) := by
  refine (uniformProbability_mono ?_).trans (uniformProbability_or_le _ _)
  intro x hx
  by_cases h : F x
  · exact .inl ⟨hx,h⟩
  exact .inr h

theorem prob_empty {E : X → Prop} {p : ℝ} (hp : 0 ≤ p) (h : ∀ x, ¬E x) :
    uniformProbability E ≤ p := by
  refine (uniformProbability_mono (F := fun _ => False) (fun x hx => h x hx)).trans ?_
  simpa [uniformProbability] using hp

end Divergent

end CircularLaw
