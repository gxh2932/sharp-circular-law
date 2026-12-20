import CircularLaw.DivComplexTests
import CircularLaw.SliceResampling

/-!
# Averaging permutations of an exact finite law
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

theorem uniform_swap {α β : Type*} [Fintype α] [Fintype β] (E : α → β → Prop) :
    finiteMean (fun a => uniformProbability (E a)) =
      finiteMean (fun b => uniformProbability (fun a => E a b)) := by
  simp_rw [← finiteMean_indicator]
  exact finiteMean_nested_comm (fun a b => if E a b then (1 : ℝ) else 0)

theorem uniform_average_permutations {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (σ : β → Equiv.Perm α) (E : α → Prop) :
    uniformProbability E =
      finiteMean (fun a => uniformProbability (fun b => E (σ b a))) := by
  rw [uniform_swap (fun a b => E (σ b a))]
  simp only [uniformProbability_reindex, finiteMean_const]

theorem uniform_average_bound {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (E : α → β → Prop) (Bad : α → Prop) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ x, ¬Bad x → uniformProbability (E x) ≤ p) :
    finiteMean (fun a => uniformProbability (E a)) ≤ uniformProbability Bad + p := by
  rw [← finiteMean_indicator Bad, ← finiteMean_const (α := α) p, ← finiteMean_add]
  apply finiteMean_mono
  intro x
  by_cases hx : Bad x
  · rw [if_pos hx]
    exact (uniformProbability_le_one _).trans (le_add_of_nonneg_right hp)
  · rw [if_neg hx, zero_add]
    exact h x hx

theorem switching_bound {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (σ : β → Equiv.Perm α) (E Bad : α → Prop) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ x, ¬Bad x → uniformProbability (fun b => E (σ b x)) ≤ p) :
    uniformProbability E ≤ uniformProbability Bad + p := by
  rw [uniform_average_permutations σ E]
  exact uniform_average_bound (fun x b => E (σ b x)) Bad hp h

theorem small_union {α ι : Type*} [Fintype α] (E : α → Prop) (F : Finset ι)
    (G : ι → α → Prop) {p : ℝ}
    (hc : ∀ x, E x → ∃ i ∈ F, G i x) (h : ∀ i ∈ F, uniformProbability (G i) ≤ p) :
    uniformProbability E ≤ F.card * p := by
  apply (uniformProbability_mono hc).trans ((uniformProbability_finset_exists_le F G).trans ?_)
  exact (Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

end Divergent

end CircularLaw
