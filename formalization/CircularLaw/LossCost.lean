import CircularLaw.LossControl

/-!
# Comparing the two regularized potentials at a fixed radius
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace LogLoss

open Divergent Dense

variable {n d a : ℕ} {r t : ℝ} {z : ℂ}

theorem shift_antitone (hr : 0 < r) (ht : r ≤ t) :
    shiftCost n z t ≤ shiftCost n z r := by
  have ht' := hr.trans_le ht
  unfold shiftCost
  apply Real.log_le_log (by positivity)
  rw [add_div,div_self ht'.ne',add_div r,div_self hr.ne']
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hr ht)

theorem total_antitone (ha : 0 < a) (hr : 0 < r) (ht : r ≤ t) :
    totalCost n d a z t ≤ totalCost n d a z r := by
  have h : rowCost d a t ≤ rowCost d a r :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left ht (by positivity))
  exact add_le_add (add_le_add (shift_antitone hr ht)
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h le_rfl) h) (by positivity)))
      (shift_antitone hr ht)

theorem fixed_level {D : ℕ → ℕ} (hd : Tendsto D atTop atTop) (hr : 0 < r) :
    ∀ᶠ n in atTop, level (D n) ≤ r := by
  have h : Tendsto (fun n => level (D n)) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 7/24 by norm_num)).comp
      (tendsto_natCast_atTop_atTop.comp hd)).inv_tendsto_atTop
  exact h.eventually (ge_mem_nhds hr)

theorem fixed_compare {D : ℕ → ℕ} (hd : Tendsto D atTop atTop)
    (hhf : ∀ᶠ n in atTop, 2*D n ≤ n) (z : ℂ) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => uniformProbability (fun x : Sample n (D n) (anchor D n) =>
      ε < |(potential z r (bulkRoot n (D n)) (fun i => (x i).1) -
        potential z r (Real.sqrt (anchor D n)) (fun i => (x i).2)) / n|)) atTop (𝓝 0) := by
  have hh := (total_rate hd hhf z).div_const ε
  rw [zero_div] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _) ?_ hh
  filter_upwards [hhf, (anchor_diverges hd).eventually_ge_atTop 4,
    hd.eventually_gt_atTop 0, fixed_level hd hr] with n hn ha hn' hl
  let f := fun x : Sample n (D n) (anchor D n) =>
      potential z r (bulkRoot n (D n)) (fun i => (x i).1)
  let g := fun x : Sample n (D n) (anchor D n) =>
      potential z r (Real.sqrt (anchor D n)) (fun i => (x i).2)
  have he := (raw_compare ha (min_le_left _ _) hn hr z).trans
    (total_antitone (by omega) (level_pos hn') hl)
  refine (finite_uniform_markov _ (fun x => |f x - g x| * (n : ℝ)⁻¹)
    hε (fun _ => by positivity) ?_).trans ?_
  · intro x hx
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), div_eq_mul_inv] at hx
    exact hx.le
  · rw [finiteMean_mul_const, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right he (by positivity)) hε.le

end LogLoss

end CircularLaw
