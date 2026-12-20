import CircularLaw.DenseBad

/-!
# Vanishing negative logarithmic loss throughout the full half-density range
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace Dense

open Divergent

variable {d m : ℕ → ℕ} {c : ℕ → ℝ} {z : ℂ}

/-- The one-quantile bound suffices above the reference ceiling. Below it
we apply the rank induction. The two bounds allow arbitrary alternation. -/
theorem tail_limit (hd : Tendsto d atTop atTop) (hh : ∀ᶠ n in atTop, 2*d n ≤ n)
    (h : Normalizer d c) (hz : z ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
      ε < meanLoss (fullShiftedSliceMatrix (z * (c n : ℂ)) x) (bulk (d n)))) atTop (𝓝 0) := by
  have h0 := (half_minimum_limit hd hh (h.shift hd hz)).add rankError_limit
  rw [zero_add] at h0
  refine squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _) ?_ h0
  have ha := anchor_diverges hd
  have hs := anchor_sparse d
  filter_upwards [lower_ranks hd h hz, quantile_bound hd hh (fun n => z * (c n : ℂ)),
    (tailCost_zero ha hs).eventually (gt_mem_nhds hε),
    quantileCost_limit.eventually (gt_mem_nhds hε), hd.eventually_gt_atTop 0, hh,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1,
    eventually_hermitization_deletion_valid (anchor d) ha hs (by norm_num : (0 : ℝ) < 1/8)
      (by norm_num)] with n hR hQ he hq h1 h2 hn hv
  have hdn : d n ≤ n := by omega
  rcases le_total (d n) (reference n) with hsmall | hlarge
  · have hq' := hv.2.1
    simp only [anchor, min_eq_left hsmall] at hq' he
    exact loss_probability _ h1 hdn hn hq' (hR hsmall) he
  · refine (uniformProbability_mono ?_).trans ((uniformProbability_or_le _ _).trans
      (add_le_add le_rfl hQ))
    intro x hx
    by_contra! hbad
    exact (hx.trans_le (loss_high h1 hdn hlarge hn hbad.1 hbad.2)).not_ge hq.le

theorem gap_limit (hd : Tendsto d atTop atTop) (hh : ∀ᶠ n in atTop, 2*d n ≤ n)
    (h : Normalizer d c) (hz : z ≠ 0) (hm : ∀ᶠ n in atTop, d n ≤ m n)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
      ε < |potential z (level (m n)) (c n) x / n - normalizedLogDeterminant (scaled (c n) x) z|))
      atTop (𝓝 0) := by
  have hp : 0 < ε/2 := by positivity
  have h0 := (half_minimum_limit hd hh (h.shift hd hz)).add (tail_limit hd hh h hz _ hp)
  rw [zero_add] at h0
  have hm' := tendsto_atTop_mono' _ hm hd
  have hi : Tendsto (fun n => ((m n : ℝ)^(1/24 : ℝ))⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/24)).comp
      (tendsto_natCast_atTop_atTop.comp hm')).inv_tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _) ?_ h0
  filter_upwards [hd.eventually_gt_atTop 0, hh, h, hm, hi.eventually (gt_mem_nhds hp)] with n
    h1 h2 hc h3 ht
  refine le_trans (uniformProbability_mono ?_) (uniformProbability_or_le _ _)
  intro x hx
  by_contra! hno
  have h4 : 0 < c n := lt_of_lt_of_le (by positivity) hc.1
  have he := hx.trans_le (difference_bound x z h1 (by omega) h3 h4 hc.2 hno.1)
  exact he.not_ge ((add_le_add ht.le hno.2).trans_eq (add_halves _))

theorem slice_tail (hd : Tendsto d atTop atTop) (hh : ∀ᶠ n in atTop, 2*d n ≤ n)
    (hz : z ≠ 0) : SliceTail d z :=
  tail_limit hd hh (sqrt_normalizer _) hz

end Dense

end CircularLaw
