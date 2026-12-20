import CircularLaw.DivTwoTrials
import CircularLaw.DivLeverage
import CircularLaw.WeightedBernoulliSmallBall

/-!
# Weighted leverage is sufficient for a small projection probability
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {s n k : ℕ} {Ω : Type*} [Fintype Ω]

def massGoal : ℝ := 20 * (1000000000000 * bernoulliScalarSmallBallConstant) ^ 2

theorem massGoal_pos : 0 < massGoal := by
  have := bernoulli_scalar_small_ball_constant_pos
  unfold massGoal
  positivity

def weightLevel (n k : ℕ) := damp n k ^ 10 / 2

theorem weight_pos (n k : ℕ) : 0 < weightLevel n k := by
  have := damp_pos n k
  unfold weightLevel
  positivity

theorem Scale.gate_weight {d : ℕ} (h : Scale n d k) :
    gate n k ^ 2 ≤ weightLevel n k ^ 2 * (1/40) := by
  have he : gate n k ≤ weightLevel n k / 10 := by
    have hp := damp_pos n k
    have hh : (damp n k) ^ 32 ≤ (damp n k) ^ (10+1) :=
      pow_le_pow_of_le_one hp.le (damp_le n k) (by decide)
    rw [pow_succ] at hh
    unfold gate weightLevel
    refine hh.trans ?_
    linarith only [mul_le_mul_of_nonneg_left h.damp_tiny (pow_nonneg hp.le 10),
      pow_nonneg hp.le 11, pow_nonneg hp.le 10]
  linarith only [pow_le_pow_left₀ (gate_pos n k).le he 2, sq_nonneg (weightLevel n k)]

theorem projection_of_scalar (V : Submodule ℂ (EuclideanSpace ℂ (Fin s)))
    (Y : Ω → EuclideanSpace ℂ (Fin s)) (q : Fin s → ℝ) (hq : ∀ i, 0 ≤ q i)
    {t γ : ℝ} (ht : 0 < t) (hγ : γ^2 ≤ t^2*(1/40))
    (hm : massGoal ≤ ∑ i ∈ heavySet V t, q i)
    (hscalar : ∀ a : Fin s → ℂ, massGoal/20 ≤ ∑ i ∈ Finset.univ.filter (fun i => t ≤ ‖a i‖), q i →
      uniformProbability (fun y => ‖columnTest a (Y y)‖ ≤ t) ≤ 1/1000000000000) :
    uniformProbability (fun y => ‖V.starProjection (Y y)‖ < γ) ≤ tiny := by
  let B := stdOrthonormalBasis ℂ V
  let E := fun x => massGoal/20 ≤
    ∑ i ∈ Finset.univ.filter (fun i => t ≤ ‖signWeights B x i‖), q i
  let G := fun y x => E x ∧ ‖columnTest (signWeights B x) (Y y)‖ ≤ t
  have hh (y) (hy : ‖V.starProjection (Y y)‖ < γ) :
      1/40 ≤ uniformProbability (G y) := by
    have he : uniformProbability (fun x => ¬‖columnTest (signWeights B x) (Y y)‖ ≤ t) ≤ 1/40 := by
      apply prob_moment (g := fun x => ‖columnTest (signWeights B x) (Y y)‖^2)
        (sq_pos_of_pos ht) (fun _ => sq_nonneg _)
      · exact fun _ hx => pow_le_pow_left₀ ht.le (le_of_not_ge hx) _
      rw [sign_energy]
      exact (pow_le_pow_left₀ (norm_nonneg _) hy.le _).trans hγ
    have hE : 1/20 ≤ uniformProbability E := signs_good B ht q hq massGoal_pos hm
    have hL := prob_remove E (fun x => ‖columnTest (signWeights B x) (Y y)‖ ≤ t)
    unfold G
    linarith only [hL,he,hE]
  have hx (x) : uniformProbability (fun y => G y x) ≤ 1/1000000000000 := by
    by_cases hE : E x
    · exact (uniformProbability_mono (fun _ hy => hy.2)).trans (hscalar _ hE)
    exact prob_empty (by norm_num) (fun _ hy => hE hy.1)
  have he := (prob_trial G hh).trans (prob_average hx)
  unfold tiny
  linarith only [he]

end Divergent

end CircularLaw
