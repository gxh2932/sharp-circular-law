import CircularLaw.DivBaseLaw
import CircularLaw.DivIntermediate

/-!
# Scales used to pay for one insertion without a dimension-dependent cost
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

def jump : ℕ := 1000000000000
def parent (n k : ℕ) := rankCost n (jump * k)
def damp (n k : ℕ) := Real.exp (-parent n k)
def gate (n k : ℕ) := damp n k ^ 32
def cap (d : ℕ) := (d : ℝ)^3
def floorRidge (n d k : ℕ) := threshold n d (2*k) * ((k : ℝ) / n)
def seed (k : ℕ) := k / 1000000

theorem parent_eq (n k : ℕ) :
    parent n k = Real.sqrt ((n : ℝ) / k) / 1000000 := by
  unfold parent rankCost jump
  rw [Nat.cast_mul, mul_comm _ (k : ℝ), ← div_div, Real.sqrt_div (by positivity : (0 : ℝ) ≤ (n : ℝ)/k)]
  norm_num

theorem parent_mul (n k : ℕ) : 1000000 * parent n k = rankCost n k := by
  rw [parent_eq, rankCost]
  ring

theorem parent_nonneg (n k : ℕ) : 0 ≤ parent n k := rankCost_nonneg _ _
theorem damp_pos (n k : ℕ) : 0 < damp n k := Real.exp_pos _
theorem damp_le (n k : ℕ) : damp n k ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (parent_nonneg _ _))
theorem gate_pos (n k : ℕ) : 0 < gate n k := pow_pos (damp_pos n k) _
theorem gate_le (n k : ℕ) : gate n k ≤ 1 :=
  pow_le_one₀ (damp_pos _ _).le (damp_le _ _)

theorem log_gate (n k : ℕ) : Real.log (gate n k) = -32 * parent n k := by
  rw [gate, Real.log_pow, damp, Real.log_exp]
  norm_num

theorem half_cost (n k : ℕ) : rankCost n (2*k) ≤ 3 / 4 * rankCost n k := by
  rw [rankCost, rankCost, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ), ← div_div]
  rw [Real.sqrt_div (by positivity)]
  have ht : (1 : ℝ) / Real.sqrt 2 ≤ 3/4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),Real.sqrt_nonneg 2]
  exact (show _ = 1 / Real.sqrt 2 * Real.sqrt ((n : ℝ) / k) by ring).trans_le
    (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _))

structure Scale (n d k : ℕ) : Prop where
  pos : 0 < d
  large : 2000000 ≤ k
  upper : k ≤ n
  degree : Real.log (d : ℝ) ≤ 8 * logGap n k
  ratio : 32 ≤ logGap n k
  absorb : 1000000000000 * logGap n k ^ 5 ≤ parent n k

theorem eventually_absorb :
    ∀ᶠ x : ℝ in atTop, 32 ≤ Real.log x ∧
        1000000000000 * Real.log x ^ 5 ≤ Real.sqrt x / 1000000 := by
  have hl := (isLittleO_log_rpow_rpow_atTop ((5 : ℕ) : ℝ)
    (s := 1/2) (by norm_num)).tendsto_div_nhds_zero
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 32, eventually_gt_atTop 0,
    hl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000000000000000000))] with x hx hx' h
  rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow, div_lt_iff₀ (Real.sqrt_pos.mpr hx')] at h
  exact ⟨hx, by linarith⟩

theorem eventually_scale {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hs : SparseDegrees d) :
    ∀ᶠ n in atTop, ∀ k, firstRank n ≤ k → k < bulkRank n (d n) → Scale n (d n) k := by
  obtain ⟨a, hb⟩ := eventually_atTop.1 eventually_absorb
  filter_upwards [(ridge_limit hd).eventually_ge_atTop a, firstRank_limit.eventually_ge_atTop 2000000,
    hd.eventually_gt_atTop 0, eventually_hermitization_deletion_valid d hd hs
      (by norm_num : (0 : ℝ) < 1/8) (by norm_num)] with n hA hk' hd' hn
  intro k hk hq
  have hk0 : 0 < k := by omega
  have h1 : ridge (d n) ≤ (n : ℝ) / k := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < k), mul_comm]
    exact ((lt_div_iff₀ (ridge_pos hd')).mp (Nat.lt_ceil.mp hq)).le
  obtain ⟨h2,h3⟩ := hb _ (hA.trans h1)
  refine ⟨hd', by omega, by unfold bulkRank at hq; omega, ?_, h2, by rwa [parent_eq]⟩
  have hh := Real.log_le_log (ridge_pos hd') h1
  rw [ridge, Real.rpow_eq_pow, Real.log_rpow (by positivity)] at hh
  unfold logGap
  linarith

end Divergent

end CircularLaw
