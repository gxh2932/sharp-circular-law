import CircularLaw.DenseRestore
import CircularLaw.DenseMinimum
import CircularLaw.DivBaseLaw
import CircularLaw.DivRankLaw

/-!
# A common scale for comparing normalized matrices across degrees
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

def reference (n : ℕ) := ⌈(n : ℝ) ^ (2/3 : ℝ)⌉₊
def level (n : ℕ) := ((n : ℝ) ^ (7/24 : ℝ))⁻¹
def anchor (d : ℕ → ℕ) (n : ℕ) := min (d n) (reference n)

variable {n d : ℕ}

theorem ref_lower (n : ℕ) : (n : ℝ) ^ (2/3 : ℝ) ≤ reference n := Nat.le_ceil _

theorem ref_upper (hn : 0 < n) : (reference n : ℝ) ≤ 2 * (n : ℝ) ^ (2/3 : ℝ) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ (2/3 : ℝ) by positivity)
  unfold reference
  linarith

theorem ref_tendsto : Tendsto reference atTop atTop := by
  suffices h : Tendsto (fun n => (reference n : ℝ)) atTop atTop from
    tendsto_natCast_atTop_iff.mp h
  exact tendsto_atTop_mono ref_lower
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/3)).comp tendsto_natCast_atTop_atTop)

theorem ref_sparse : SparseDegrees reference := by
  have hi := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop.const_mul 2
  rw [mul_zero] at hi
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hi
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n : ℝ) := by positivity
  refine (div_le_div_of_nonneg_right (ref_upper hn) hp.le).trans_eq ?_
  change _ = 2 * ((n : ℝ) ^ (1/3 : ℝ))⁻¹
  rw [← div_eq_mul_inv, div_eq_div_iff hp.ne' (by positivity), mul_assoc,
    ← Real.rpow_add hp]
  norm_num


theorem ref_le (n : ℕ) : reference n ≤ n := by
  rcases n.eq_zero_or_pos with h | h
  · simp [reference, h, Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast h
  exact Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le h1
    (by norm_num : (2/3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))

theorem anchor_lower (hdn : d ≤ n) : reference d ≤ min d (reference n) := by
  refine le_min (ref_le d) (Nat.ceil_mono ?_)
  exact Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hdn) (by norm_num)

theorem anchor_diverges {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    Tendsto (anchor d) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [hd.eventually_ge_atTop m, ref_tendsto.eventually_ge_atTop m] with n h1 h2
  exact le_min h1 h2

theorem anchor_sparse (d : ℕ → ℕ) : SparseDegrees (anchor d) := by
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) ref_sparse
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (by positivity)

theorem anchor_half {d : ℕ → ℕ} (hh : ∀ᶠ n in atTop, 2*d n ≤ n) :
    ∀ᶠ n in atTop, 2*anchor d n ≤ n := by
  filter_upwards [hh] with n h
  unfold anchor
  omega

theorem anchor_first (d : ℕ → ℕ) :
    ∀ᶠ n in atTop, 1024 * anchor d n ≤ firstRank n := by
  have hp := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/12)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hp.eventually_ge_atTop 2048, eventually_gt_atTop 0] with n hh hn
  have ht : 2048 ≤ (n : ℝ)^(1/12 : ℝ) := hh
  have hx : 1024 * (anchor d n : ℝ) ≤ firstRank n := by
    refine le_trans ?_ (firstRank_bounds hn).1
    have he : (n : ℝ)^(3/4 : ℝ) = (n : ℝ)^(1/12 : ℝ) * (n : ℝ)^(2/3 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]
      norm_num
    rw [he]
    have hb : (anchor d n : ℝ) ≤ reference n := Nat.cast_le.mpr (min_le_right _ _)
    linarith [ref_upper hn, mul_le_mul_of_nonneg_right ht
      (by positivity : 0 ≤ (n : ℝ)^(2/3 : ℝ))]
  exact_mod_cast hx

theorem level_pos (hn : 0 < n) : 0 < level n := by unfold level; positivity

theorem root_level (hn : 0 < n) :
    (n : ℝ) ^ (1/24 : ℝ) ≤ Real.sqrt (reference n) * level n := by
  rw [level, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← Real.rpow_add (by positivity)]
  have h := Real.sqrt_le_sqrt (ref_lower n)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ))] at h
  convert h using 2
  norm_num

theorem high_ridge (hn : 0 < n) (hd : reference n ≤ d) :
    (n : ℝ) ^ (1/12 : ℝ) ≤ ridge d := by
  have hh := Real.rpow_le_rpow (by positivity) ((ref_lower n).trans (Nat.cast_le.mpr hd))
    (by norm_num : (0 : ℝ) ≤ 1/8)
  rw [← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ))] at hh
  rwa [show (2/3 : ℝ) * (1/8) = 1/12 by norm_num] at hh

theorem high_bulk (hd : 0 < d) (hdn : d ≤ n) {c : ℝ} (hc : c ≤ Real.sqrt d) :
    c * level n / bulk d ≤ ((n : ℝ) ^ (1/24 : ℝ))⁻¹ := by
  have hn : 0 < n := by omega
  have hN : 0 < (n : ℝ) := by positivity
  have hD : 0 < (d : ℝ) := by positivity
  have hq : Real.sqrt d = bulk d * (d : ℝ) ^ (1/4 : ℝ) := by
    unfold bulk ridge
    rw [Real.sqrt_eq_rpow, Real.rpow_eq_pow, ← Real.rpow_mul_natCast hD.le, ← Real.rpow_add hD]
    norm_num
  rw [hq] at hc
  have ht : (n : ℝ) ^ (1/4 : ℝ) * level n = ((n : ℝ) ^ (1/24 : ℝ))⁻¹ := by
    unfold level
    rw [ ← Real.rpow_neg hN.le, ← Real.rpow_neg hN.le, ← Real.rpow_add hN]
    norm_num
  rw [← ht, div_le_iff₀ (bulk_pos hd), mul_comm _ (bulk d), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hD.le (by exact_mod_cast hdn) (by norm_num)) (bulk_pos hd).le))
      (level_pos hn).le

end Dense

end CircularLaw
