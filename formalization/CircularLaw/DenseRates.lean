import CircularLaw.DenseParameters

/-!
# Vanishing deterministic error terms in the normalized comparison
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

theorem log_rate {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ p) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem row_rate :
    Tendsto (fun n => rowCost n (reference n) (level n)) atTop (𝓝 0) := by
  have hp : (0 : ℝ) < 1/24 := by norm_num
  have hi : Tendsto (fun n : ℕ => ((n : ℝ) ^ (1/24 : ℝ))⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h := (hi.add (log_rate hp)).const_mul 600
  simp only [add_zero, mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold rowCost level; positivity) ?_ h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hl := rowLogDegree_ge_one hn
  have hl' : Real.sqrt (rowLogDegree n) ≤ rowLogDegree n := by
    nlinarith [Real.sq_sqrt (show 0 ≤ rowLogDegree n by linarith)]
  calc
    _ ≤ 300 * rowLogDegree n / ((n : ℝ) ^ (1/24 : ℝ) / 2) := by
      unfold rowCost
      rw [div_mul_eq_mul_div]
      exact div_le_div₀ (by linarith) (by linarith) (by positivity)
        (div_le_div_of_nonneg_right (root_level hn) (by norm_num))
    _ = _ := by rw [rowLogDegree_eq n hn]; ring

theorem shift_rate {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hh : ∀ᶠ n in atTop, 2*d n ≤ n) (z : ℂ) :
    Tendsto (fun n => shiftCost n z (level (d n)) / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 3 * (Real.log (n : ℝ) / n)) atTop (𝓝 0) := by
    simpa using (log_rate zero_lt_one).const_mul 3
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  suffices he : ∀ᶠ n in atTop, 0 ≤ shiftCost n z (level (d n)) ∧
      shiftCost n z (level (d n)) ≤ 3 * Real.log n by
    refine squeeze_zero' (he.mono fun n hh => div_nonneg hh.1 (by positivity)) ?_ h
    filter_upwards [he] with n hn'
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hn'.2 (by positivity)
  filter_upwards [hn.eventually_ge_atTop 3, hn.eventually_ge_atTop ‖z‖, hh,
      hd.eventually_gt_atTop 0] with n h3 hz hh' hd'
  have h1 : 1 ≤ (n : ℝ) := by linarith
  have hp : 0 < (n : ℝ) := by linarith
  have h2 : 1 ≤ (d n : ℝ) := by exact_mod_cast hd'
  have hη := level_pos hd'
  have ht : level (d n) ≤ 1 := inv_le_one_of_one_le₀
    (Real.one_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 7/24))
  have ht' : (level (d n))⁻¹ ≤ n := by
    rw [level, inv_inv]
    exact (Real.rpow_le_rpow (by positivity : 0 ≤ (d n : ℝ))
      (Nat.cast_le.mpr (show d n ≤ n by omega)) (by norm_num : (0 : ℝ) ≤ 7/24)).trans
      ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (7/24 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _))
  unfold shiftCost
  constructor
  · exact Real.log_nonneg ((le_div_iff₀ hη).mpr (by linarith [norm_nonneg z]))
  · calc
      _ ≤ Real.log ((n : ℝ)^3) := by
        apply Real.log_le_log (by positivity)
        rw [div_eq_mul_inv, pow_succ]
        exact mul_le_mul (by nlinarith) ht' (by positivity) (by positivity)
      _ = _ := by rw [Real.log_pow]; norm_num

theorem anchor_row_rate {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hh : ∀ᶠ n in atTop, 2*d n ≤ n) :
    Tendsto (fun n => rowCost (d n) (anchor d n) (level (d n))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold rowCost level; positivity)
    ?_ (row_rate.comp hd)
  filter_upwards [hh, hd.eventually_gt_atTop 0, (ref_tendsto.comp hd).eventually_gt_atTop 0]
    with n hn hp hr
  have hh' : reference (d n) ≤ anchor d n := anchor_lower (by omega : d n ≤ n)
  have hr' : 0 < reference (d n) := hr
  have := level_pos hp
  simp only [Function.comp_apply, rowCost]
  gcongr

theorem total_rate {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hh : ∀ᶠ n in atTop, 2*d n ≤ n) (z : ℂ) :
    Tendsto (fun n => totalCost n (d n) (anchor d n) z (level (d n)) / n) atTop (𝓝 0) := by
  have hr := anchor_sparse d
  unfold SparseDegrees at hr
  have ht := anchor_row_rate hd hh
  have hc : Tendsto (fun n => compareCost n (d n) (anchor d n) (level (d n)))
      atTop (𝓝 0) := by
    simpa [compareCost] using (ht.add (hr.const_mul 2)).add ht
  have h := ((shift_rate hd hh z).add hc).add (shift_rate hd hh z)
  simp only [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold totalCost
  rw [add_div, add_div, mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)]

end Dense

end CircularLaw
