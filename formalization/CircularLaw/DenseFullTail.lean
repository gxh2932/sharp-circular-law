import CircularLaw.DenseOutlier

/-!
# Complement transfer of the determinant and its zero event
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace Dense

open Divergent

variable {n d : ℕ} {ε : ℝ} {z : ℂ}

theorem complement_exception (hd : 2 ≤ d) (hc : 2 ≤ n-d)
    (h : ‖z‖+1 ≤ Real.sqrt (min d (n-d) : ℕ)) (he : Real.log (2*(n : ℝ))/n ≤ ε/2)
    (x : RowSliceMatrix n d) (hx : exception ε z x) :
    exception (ε/2) (-z) (complement (by omega : d ≤ n) x) := by
  have hv : d ≤ n := by omega
  have hN : 0 < n := by omega
  have h1 := rowRoot_bounds hd (by omega : d+2 ≤ n)
  have h2 := rowRoot_bounds hc (by omega : (n-d)+2 ≤ n)
  have ha := root_distance (n := n) (z := z) (a := rowRoot n d)
    (h.trans ((Real.sqrt_le_sqrt (Nat.cast_le.mpr (min_le_left d (n-d)))).trans h1.1)) h1.2
  have hb : 1 ≤ ‖z - (-rowRoot n (n-d))‖ ∧ ‖z - (-rowRoot n (n-d))‖ ≤ 2*(n : ℝ) := by
    apply root_distance
    · rw [norm_neg]
      exact h.trans ((Real.sqrt_le_sqrt (Nat.cast_le.mpr (min_le_right d (n-d)))).trans h2.1)
    · rw [norm_neg]
      exact h2.2
  unfold exception at *
  by_contra! hno
  obtain ⟨hp,hgap⟩ := log_exchange (complement_product hv hN x z)
    (norm_pos_iff.mpr hno.1) ha hb
  have hs : circularLogPotential (-z) = circularLogPotential z := by
    rw [circular_log_potential_radial,circular_log_potential_radial,norm_neg]
  have he' := hno.2
  rw [hs] at he'
  rcases hx with hzero | hbig
  · exact (norm_pos_iff.mp hp) hzero
  · exact hbig.not_ge ((abs_sub_le _ (normalizedLogDeterminant
      (normalizedMatrix (complement hv x)) (-z)) _).trans
      ((add_le_add (hgap.trans he) he').trans_eq (add_halves _)))

theorem outlier_cost_limit :
    Tendsto (fun n : ℕ => Real.log (2*(n : ℝ))/n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log 2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) := by
    simpa using log_rate zero_lt_one
  have h := h1.add h2
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.log_mul (by norm_num) (by positivity), add_div]

set_option maxHeartbeats 600000 in
theorem full_tail (D : ℕ → ℕ)
    (hd : Tendsto (fun n => min (D n) (n-D n)) atTop atTop)
    (hz : z ≠ 0) (hε : 0 < ε) :
    Tendsto (tail D ε z) atTop (𝓝 0) := by
  let a := fun n => min (D n) (n-D n)
  have hh : ∀ᶠ n in atTop, 2*a n ≤ n := Eventually.of_forall fun n => by unfold a; omega
  have hp : 0 < ε/2 := by positivity
  have ht := (half_tail hd hh hz hp).add (half_tail hd hh (neg_ne_zero.mpr hz) hp)
  rw [add_zero] at ht
  have hr := Real.tendsto_sqrt_atTop.comp
    (show Tendsto (fun n => (a n : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop.comp hd)
  refine squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _) ?_ ht
  filter_upwards [hd.eventually_ge_atTop 2, hr.eventually_ge_atTop (‖z‖+1),
      outlier_cost_limit.eventually (gt_mem_nhds hp)] with n hn hs he
  rcases le_total (D n) (n-D n) with hlo | hhi
  · refine le_add_of_le_of_nonneg ?_ (uniformProbability_nonneg _)
    change _ ≤ uniformProbability (exception (ε/2) z :
      RowSliceMatrix n (min (D n) (n-D n)) → Prop)
    rw [min_eq_left hlo]
    apply uniformProbability_mono
    rintro x (hx|hx)
    · exact Or.inl hx
    · exact Or.inr (lt_of_le_of_lt (by linarith : ε/2 ≤ ε) hx)
  · refine le_add_of_nonneg_of_le (uniformProbability_nonneg _) ?_
    change _ ≤ uniformProbability (exception (ε/2) (-z) :
      RowSliceMatrix n (min (D n) (n-D n)) → Prop)
    rw [min_eq_right hhi]
    have hv : D n ≤ n := by omega
    refine le_trans ?_ (uniformProbability_reindex (complement hv) (exception (ε/2) (-z))).le
    exact uniformProbability_mono (fun x hx => complement_exception (by omega : 2 ≤ D n)
      (by omega : 2 ≤ n-D n) hs he.le x hx)

end Dense

end CircularLaw
