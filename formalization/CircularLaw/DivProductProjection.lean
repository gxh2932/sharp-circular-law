import CircularLaw.DivUnequalLaw

/-!
# Projection anti-concentration on independent, non-identical finite fibers
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped NNReal

variable {s : ℕ} {α : Fin s → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]

theorem product_projection (V : Submodule ℂ (EuclideanSpace ℂ (Fin s)))
    (Y : (∀ i, α i) → EuclideanSpace ℂ (Fin s)) (E : ∀ i, α i → Prop)
    (hy : ∀ x i, Y x i = if E i (x i) then 1 else 0)
    (q : Fin s → ℝ) (he : ∀ i, uniformProbability (E i) = q i) (hl : ∀ i, q i ≤ 1/2)
    {t γ : ℝ} (ht : 0 < t) (hγ : γ^2 ≤ t^2*(1/40))
    (hm : massGoal ≤ ∑ i ∈ heavySet V t, q i) :
    uniformProbability (fun y => ‖V.starProjection (Y y)‖ < γ) ≤ tiny := by
  letI : ∀ i, MeasurableSpace (α i) := fun _ => ⊤
  letI : ∀ i, MeasurableSingletonClass (α i) := fun _ => ⟨fun _ => trivial⟩
  have hq : ∀ i, 0 ≤ q i := fun i => (uniformProbability_nonneg _).trans_eq (he i)
  let p : Fin s → ℝ≥0 := fun i => ⟨q i, hq i⟩
  have hp (i) : p i ≤ 1 := by
    change q i ≤ (1:ℝ)
    linarith [hl i]
  apply projection_of_scalar V Y q hq ht hγ hm
  intro a ha
  have hb := unequal_ball p hp hl a (Finset.univ.filter (fun i => t ≤ ‖a i‖)) ht
    (fun _ hi => (Finset.mem_filter.mp hi).2) ha
  rw [unequal_law E p hp he a, map_measureReal_apply (measurable_of_countable _)
    measurableSet_closedBall] at hb
  have hx (x : ∀ i, α i) : columnTest a (Y x) = ∑ i, if E i (x i) then a i else 0 := by
    simp only [columnTest, hy, mul_ite, mul_one, mul_zero]
  simp only [hx]
  rw [← finiteUniformMeasure_real]
  simpa only [Set.preimage,Metric.mem_closedBall,dist_zero_right] using hb

end Divergent

end CircularLaw
