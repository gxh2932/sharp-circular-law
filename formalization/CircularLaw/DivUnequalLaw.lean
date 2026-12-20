import CircularLaw.DivUnequalBall

/-!
# Independent indicators under products of arbitrary uniform finite laws
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open ProbabilityTheory
open scoped NNReal

theorem coordinate_law {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (E : α → Prop) (p : ℝ≥0) (hp : p ≤ 1)
    (he : uniformProbability E = p) :
    (finiteUniformMeasure α).map (fun x => decide (E x)) = bernoulliCoordinateLaw p hp := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    bernoulliCoordinateLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp [PMF.bernoulli_apply])).mp
  cases b
  · rw [show (fun x => decide (E x)) ⁻¹' {false} = {x | ¬E x} by ext; simp]
    rw [← Measure.real,finiteUniformMeasure_real,uniformProbability_not,he]
    have hb : (p : ENNReal) ≤ 1 := by exact_mod_cast hp
    simp [PMF.bernoulli_apply, ENNReal.toReal_sub_of_le hb (by simp)]
  · rw [show (fun x => decide (E x)) ⁻¹' {true} = {x | E x} by ext; simp]
    rw [← Measure.real,finiteUniformMeasure_real, he]
    simp [PMF.bernoulli_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]

theorem unequal_law (E : ∀ i, α i → Prop) (p : ι → ℝ≥0) (hp : ∀ i, p i ≤ 1)
    (he : ∀ i, uniformProbability (E i) = p i) (a : ι → ℂ) :
    productSumLaw (fun i => weightedBernoulliLaw (p i) (hp i) (a i)) =
      (finiteUniformMeasure (∀ i, α i)).map
        (fun x => ∑ i, if E i (x i) then a i else 0) := by
  let X := fun i : ι => fun x : ∀ i, α i => if E i (x i) then a i else 0
  let μ := Measure.pi (fun i => finiteUniformMeasure (α i))
  have hX : ∀ i, Measurable (X i) := fun _ => measurable_of_countable _
  have hInd : iIndepFun X μ :=
    iIndepFun_pi (fun i => (measurable_of_countable
      (fun y => if E i y then a i else 0)).aemeasurable)
  have hMarg (i : ι) : μ.map (X i) = weightedBernoulliLaw (p i) (hp i) (a i) := by
    have ex : X i = (weightedBernoulliValue (a i)) ∘ (fun y => decide (E i y)) ∘
        (fun x : ∀ i, α i => x i) := by
      ext x
      by_cases h : E i (x i) <;> simp [X,h,weightedBernoulliValue]
    rw [ex, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      ← Measure.map_map (measurable_of_countable _) (measurable_pi_apply i)]
    unfold μ
    rw [(measurePreserving_eval (fun i => finiteUniformMeasure (α i)) i).map_eq,
      coordinate_law (E i) (p i) (hp i) (he i)]
    rfl
  rw [finiteUniformMeasure_pi]
  simpa only [hMarg] using productSumLaw_eq_independent_sum μ X hX hInd

end Divergent

end CircularLaw
