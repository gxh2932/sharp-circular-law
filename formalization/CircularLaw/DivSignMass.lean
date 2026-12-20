import CircularLaw.DivFreshRow
import CircularLaw.RademacherLinearMoments
import CircularLaw.FairBooleanSmallBall
import CircularLaw.SliceResampling

/-!
# A random sign combination detects many weighted coordinates
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped InnerProductSpace

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

theorem sign_second (a : ι → ℂ) :
    finiteMean (fun x => ‖rademacherLinearForm a x‖^2) = ∑ i, ‖a i‖ ^ 2 := by
  simpa only [bernoulli_half_cube_law, integral_finiteUniformMeasure] using
    rademacher_linear_form_second_moment a

theorem sign_fourth (a : ι → ℂ) :
    finiteMean (fun x => ‖rademacherLinearForm a x‖^4) ≤ 5*(∑ i, ‖a i‖ ^ 2)^2 := by
  simpa only [bernoulli_half_cube_law, integral_finiteUniformMeasure] using
    rademacher_linear_form_fourth_moment a

theorem sign_large (a : ι → ℂ) {t : ℝ} (ht : 0 < t) (ha : 4*t^2 ≤ ∑ i, ‖a i‖^2) :
    1/10 ≤ uniformProbability (fun x => t ≤ ‖rademacherLinearForm a x‖) := by
  let Q := ∑ i, ‖a i‖^2
  let F := fun x => ‖rademacherLinearForm a x‖
  have hQ : 0 < Q := lt_of_lt_of_le (by positivity) ha
  have he (x : ι → Bool) :
      (10*Q) * F x ^ 2 ≤ (5/2)*Q^2 + F x ^ 4 +
        (25*Q^2) * (if t ≤ F x then (1:ℝ) else 0) := by
    split
    · nlinarith [sq_nonneg (F x ^ 2 - 5 * Q)]
    · rename_i hlt
      have hb : 4*F x^2 ≤ Q :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge hlt) 2)
          (by norm_num : (0:ℝ) ≤ 4)).trans ha
      nlinarith [mul_le_mul_of_nonneg_left hb hQ.le, sq_nonneg (F x ^ 2)]
  have hh := finiteMean_mono he
  rw [finiteMean_const_mul,finiteMean_add,finiteMean_add,finiteMean_const,finiteMean_const_mul,
    finiteMean_indicator, sign_second] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hQ)
  unfold Q F at *
  linarith only [hh, sign_fourth a]

theorem prob_moment {g : Ω → ℝ} {E : Ω → Prop} {t p : ℝ} (ht : 0 < t)
    (hg : ∀ x, 0 ≤ g x) (he : ∀ x, E x → t ≤ g x) (ha : finiteMean g ≤ t * p) :
    uniformProbability E ≤ p := by
  apply le_of_mul_le_mul_left _ ht
  rw [← finiteMean_indicator E, ← finiteMean_const_mul]
  refine le_trans (finiteMean_mono ?_) ha
  intro x
  by_cases hx : E x
  · simpa [hx] using he x hx
  simpa [hx] using hg x

omit [Fintype ι] [DecidableEq ι] in
theorem weighted_many [Nonempty Ω] (q : ι → ℝ) (S : Finset ι) (E : ι → Ω → Prop)
    (hq : ∀ i, 0 ≤ q i) (hS : 0 < ∑ i ∈ S, q i)
    (he : ∀ i ∈ S, 1/10 ≤ uniformProbability (E i)) :
    1/20 ≤ uniformProbability (fun x =>
      (∑ i ∈ S, q i)/20 ≤ ∑ i ∈ S, q i * if E i x then 1 else 0) := by
  let Q := ∑ i ∈ S, q i
  let G := fun x => ∑ i ∈ S, q i * if E i x then (1:ℝ) else 0
  have hmean : Q*(1/10) ≤ finiteMean G := by
    unfold G Q
    rw [finiteMean_finset_sum S (fun i x => q i * if E i x then 1 else 0),Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [finiteMean_const_mul,finiteMean_indicator]
    exact mul_le_mul_of_nonneg_left (he i hi) (hq i)
  have hb (x) : G x ≤ Q/20 + Q*(if Q/20 ≤ G x then (1:ℝ) else 0) := by
    split
    · have hx : G x ≤ Q := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hh : E i x <;> simp [hh,hq i]
      have : 0 < Q := hS
      linarith
    · linarith
  have hh := finiteMean_mono hb
  rw [finiteMean_add,finiteMean_const,finiteMean_const_mul,finiteMean_indicator] at hh
  change 1 / 20 ≤ uniformProbability (fun x => Q/20 ≤ G x)
  apply le_of_mul_le_mul_left _ (show 0 < Q from hS)
  linarith only [hh,hmean]

end Divergent

end CircularLaw
