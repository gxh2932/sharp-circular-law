import CircularLaw.DivScale

/-!
# The rank difference covers every successful insertion
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

namespace Scale
variable {n d k : ℕ}

theorem rank_pos (p : Scale n d k) : 0 < k := by have := p.large; omega
theorem ambient (p : Scale n d k) : 0 < n := p.rank_pos.trans_le p.upper

theorem gap_absorb (p : Scale n d k) :
    1000000000000 * logGap n k ≤ parent n k :=
  (mul_le_mul_of_nonneg_left (gap_le_fifth (by linarith [p.ratio] : 1 ≤ logGap n k))
    (by norm_num : (0 : ℝ) ≤ 1000000000000)).trans p.absorb

theorem parent_large (p : Scale n d k) : 1000000000000 ≤ parent n k := by
  linarith only [p.gap_absorb,p.ratio]

theorem floor_pos (p : Scale n d k) : 0 < floorRidge n d k :=
  mul_pos (threshold_pos p.pos _ _) (div_pos (by exact_mod_cast p.rank_pos) (by exact_mod_cast p.ambient))

theorem log_floor (p : Scale n d k) : Real.log (floorRidge n d k) =
    Real.log (bulk d) - rankCost n (2*k) - logGap n k := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast p.rank_pos
  have hn : 0 < (n : ℝ) := by exact_mod_cast p.ambient
  rw [floorRidge, Real.log_mul (threshold_pos p.pos _ _).ne' (by positivity),
    log_threshold p.pos, logGap, Real.log_div hk.ne' hn.ne', Real.log_div hn.ne' hk.ne']
  ring

theorem floor_le (p : Scale n d k) : floorRidge n d k ≤ bulk d := by
  apply (Real.log_le_log_iff p.floor_pos (bulk_pos p.pos)).mp
  rw [p.log_floor]
  linarith only [rankCost_nonneg n (2*k),p.ratio]

theorem floor_le_degree (p : Scale n d k) : floorRidge n d k ≤ d := by
  refine p.floor_le.trans ((Real.log_le_log_iff (bulk_pos p.pos)
    (by exact_mod_cast p.pos : 0 < (d : ℝ))).mp ?_)
  rw [log_bulk p.pos]
  linarith only [Real.log_natCast_nonneg d]

theorem floor_start (p : Scale n d k) {M : ℕ} (h : M ≤ n) :
    (M : ℝ) * (floorRidge n d k / threshold n d (2*k)) ≤ k := by
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
    (div_pos p.floor_pos (threshold_pos p.pos _ _)).le) (le_of_eq ?_)
  have hn := p.ambient
  have ht := threshold_pos p.pos n (2*k)
  unfold floorRidge
  field_simp

theorem gate_cap (p : Scale n d k) : gate n k ≤ cap d :=
  (gate_le _ _).trans (one_le_pow₀ (by exact_mod_cast p.pos : (1 : ℝ) ≤ d))

theorem payment (p : Scale n d k) :
    4*(1 + 8*charge (gate n k) (cap d)) ≤
      Real.log (floorRidge n d k) - Real.log (threshold n d k) := by
  rw [p.log_floor, log_threshold p.pos, charge, log_gate, cap, Real.log_pow]
  push_cast
  linarith only [p.ratio, p.gap_absorb, p.degree, half_cost n k, parent_mul n k]

theorem reserve_budget (p : Scale n d k) :
    1000000000000 * (n : ℝ) * d * damp n k ≤ k := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast p.rank_pos
  have hn : 0 < (n : ℝ) := by exact_mod_cast p.ambient
  have hd : 0 < (d : ℝ) := by exact_mod_cast p.pos
  have h := p.gap_absorb
  have hr := p.ratio
  have hD := p.degree
  have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000000000000)
  rw [logGap, Real.log_div hn.ne' hk.ne'] at h hr hD
  unfold damp
  apply (Real.log_le_log_iff (by positivity) hk).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) hd.ne', Real.log_mul (by norm_num) hn.ne']
  linarith

theorem reserve_light (p : Scale n d k) : 1000000000000 * (n : ℝ) * damp n k ≤ k := by
  apply le_trans _ p.reserve_budget
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast p.pos
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1) (damp_pos _ _).le

theorem damp_tiny (p : Scale n d k) : 1000000000000 * damp n k ≤ 1 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast p.ambient
  apply le_of_mul_le_mul_right _ hn
  linarith only [p.reserve_light, Nat.cast_le (α := ℝ) |>.mpr p.upper]
end Scale

end Divergent

end CircularLaw
