import CircularLaw.DivSignProjection

/-!
# Anti-concentration for non-identical Bernoulli coordinates including zero parameters
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped NNReal

variable {ι : Type*} [Fintype ι]

theorem unequal_moment (p : ι → ℝ≥0) (hp : ∀ i, p i ≤ 1) (hl : ∀ i, (p i:ℝ) ≤ 1/2)
    (a : ι → ℂ) (S : Finset ι) {t : ℝ} (ht : 0 ≤ t) (hs : ∀ i ∈ S, t ≤ ‖a i‖) :
    (∑ i ∈ S, (p i:ℝ)) * t ^ 2 ≤
      ∑ i, truncatedSymmetrizedMoment (weightedBernoulliLaw (p i) (hp i) (a i)) t := by
  rw [Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun i _ _ => weighted_bernoulli_truncated_moment_nonneg (p i) (hp i) (a i) t))
  apply Finset.sum_le_sum
  intro i hi
  rw [weighted_bernoulli_symmetrized_truncated_moment _ _ _ ht (hs i hi)]
  exact mul_le_mul_of_nonneg_right (by nlinarith [hl i,(p i).coe_nonneg]) (sq_nonneg t)

theorem unequal_ball (p : ι → ℝ≥0) (hp : ∀ i, p i ≤ 1) (hl : ∀ i, (p i:ℝ) ≤ 1/2)
    (a : ι → ℂ) (S : Finset ι) {t : ℝ} (ht : 0 < t) (hs : ∀ i ∈ S, t ≤ ‖a i‖)
    (hm : massGoal/20 ≤ ∑ i ∈ S, (p i:ℝ)) :
    (productSumLaw (fun i => weightedBernoulliLaw (p i) (hp i) (a i))).real
      (Metric.closedBall 0 t) ≤ 1/1000000000000 := by
  have hc := bernoulli_scalar_small_ball_constant_pos
  have he := (mul_le_mul_of_nonneg_right hm (sq_nonneg t)).trans (unequal_moment p hp hl a S ht.le hs)
  let M := ∑ i, truncatedSymmetrizedMoment (weightedBernoulliLaw (p i) (hp i) (a i)) t
  have hM : 0 < M := lt_of_lt_of_le (by have := massGoal_pos; positivity) he
  have hroot : 1000000000000 * bernoulliScalarSmallBallConstant * t ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    unfold massGoal at he
    rw [mul_pow]
    convert he using 1
    ring
  refine (product_sum_small_ball_le_truncated_moment _ ht le_rfl hM 0).trans ?_
  rw [div_le_iff₀ (by positivity)]
  unfold bernoulliScalarSmallBallConstant at hroot
  change (24 * Real.exp 1 / Real.pi) * t ≤ 1/1000000000000 * Real.sqrt M
  simp only [div_eq_mul_inv] at hroot ⊢
  linarith only [hroot,show 0 ≤ Real.sqrt M from Real.sqrt_nonneg _]

end Divergent

end CircularLaw
