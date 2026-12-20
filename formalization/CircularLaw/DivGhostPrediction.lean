import CircularLaw.DivGhostSample

/-!
# Entropy budget for predicting row swaps from a low-dimensional subspace
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {s k : ℕ}

def feature (U : Submodule ℂ (EuclideanSpace ℂ (Fin s))) (i : Fin s) : U →ₗ[ℝ] ℂ :=
  ((EuclideanSpace.projₗ i).comp U.subtype).restrictScalars ℝ

theorem feature_apply (U : Submodule ℂ (EuclideanSpace ℂ (Fin s))) (i : Fin s) (v : U) :
    feature U i v = v.val i := rfl

theorem exp_box_small : 10^20 * (Real.exp (-1024) * intensity) ≤ 10^24 := by
  have hh : (10:ℝ)^20 ≤ Real.exp 512 := by
    have hu : (2 : ℝ)^80 ≤ Real.exp 80 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]) 80
        |>.trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
    exact le_trans (by norm_num : (10:ℝ)^20 ≤ 2^80)
      (hu.trans (Real.exp_le_exp.mpr (by norm_num)))
  have h1 : (10:ℝ)^20 * beta ≤ 1 := by
    unfold beta
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    simpa using hh
  have h2 : Real.exp (-1024) = beta * beta := by
    rw [beta,← Real.exp_add]
    norm_num
  rw [h2,mul_assoc, mul_comm beta intensity,intensity_exact,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h1 (by norm_num)).trans_eq (one_mul _)

theorem ghost_entropy (U : Submodule ℂ (EuclideanSpace ℂ (Fin s)))
    (hU : Module.finrank ℂ U ≤ jump * k) (hk : 0 < k)
    (S : Finset (Fin s)) (hS : (S.card : ℝ) ≤ unionCap k) :
    Real.exp (4 * Real.exp (-1024) * S.card + 1024 * Module.finrank ℝ U +
      (Real.exp (-1024) * S.card + 1024 * k) - (testSize k-k) * Real.log 2) ≤ tiny := by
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
  have h₄ : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine le_trans (b := Real.exp (-1000000000)) (Real.exp_le_exp.mpr ?_) ?_
  · unfold unionCap at h₁
    unfold testSize
    linarith only [h₁,h₂,h₃,h₄,hdim]
  unfold tiny
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
  linarith [Real.add_one_le_exp (1000000000 : ℝ)]

def region (v : EuclideanSpace ℂ (Fin s)) (r : ℝ) := Finset.univ.filter (fun i => Outside r (v i))

theorem region_mem (v : EuclideanSpace ℂ (Fin s)) (r : ℝ) (i : Fin s) :
    i ∈ region v r ↔ Outside r (v i) := by simp [region]

theorem region_pattern (U : Submodule ℂ (EuclideanSpace ℂ (Fin s)))
    {v : EuclideanSpace ℂ (Fin s)} (hv : v ∈ U) (r : ℝ) (S : Finset (Fin s)) :
    region v r ∩ S ∈ boxPatterns S (feature U) r := by
  have he : region v r ∩ S = S.filter (fun i => Outside r (feature U i ⟨v,hv⟩)) := by
    ext i
    simp [region_mem,feature_apply,and_comm]
  rw [he]
  exact mem_boxPatterns _ _ _ _

end Divergent

end CircularLaw
