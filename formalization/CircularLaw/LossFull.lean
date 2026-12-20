import CircularLaw.LossExchange

/-!
# A common radius on both sides of half density
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace LogLoss

open Divergent Dense

theorem full_removable {D : ℕ → ℕ}
    (hd : Tendsto (fun n => min (D n) (n-D n)) atTop atTop) {z : ℂ} (hz : z ≠ 0) :
    Removable (Ω := fun n => RowSliceMatrix n (D n))
      (fun _ x => normalizedMatrix x - z • 1) := by
  intro ε hε
  let a := fun n => min (D n) (n-D n)
  have hh : ∀ᶠ n in atTop, 2*a n ≤ n := Eventually.of_forall fun n => by unfold a; omega
  have hp : 0 < ε/4 := by positivity
  obtain ⟨u,hu,hu'⟩ := half_removable hd hh hz ε hε
  obtain ⟨v,hv,hv'⟩ := half_removable hd hh (neg_ne_zero.mpr hz) _ hp
  let r := min u v
  have hpos : 0 < r := lt_min hu hv
  refine ⟨r,hpos,?_⟩
  have ht := hu'.add hv'
  rw [add_zero] at ht
  have hr := Real.tendsto_sqrt_atTop.comp
    (show Tendsto (fun n => (a n : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop.comp hd)
  refine squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _) ?_ ht
  filter_upwards [hd.eventually_ge_atTop 2, hr.eventually_ge_atTop (‖z‖+1),
    outlier_cost_limit.eventually (gt_mem_nhds hp), fixed_level hd hpos,
    (shift_rate hd hh z).eventually (gt_mem_nhds hp)] with n hn hs he hl hshift
  rcases le_total (D n) (n-D n) with hlo | hhi
  · refine le_add_of_le_of_nonneg ?_ (uniformProbability_nonneg _)
    change _ ≤ uniformProbability (fails z u ε : RowSliceMatrix n (min (D n) (n-D n)) → Prop)
    rw [min_eq_left hlo]
    exact uniformProbability_mono (fun _ => bad_mono hpos (min_le_left _ _))
  · refine le_add_of_nonneg_of_le (uniformProbability_nonneg _) ?_
    change _ ≤ uniformProbability
      (fails (-z) v (ε/4) : RowSliceMatrix n (min (D n) (n-D n)) → Prop)
    rw [min_eq_right hhi]
    have hle : D n ≤ n := by omega
    have hc : shiftCost n z r / n ≤ ε/4 :=
      (div_le_div_of_nonneg_right (shift_antitone (level_pos (by omega)) hl)
        (Nat.cast_nonneg _)).trans hshift.le
    refine le_trans ?_ (uniformProbability_reindex (complement hle) (fails (-z) v (ε/4))).le
    exact uniformProbability_mono (fun x hx => bad_mono hpos (min_le_right _ _)
      (complement_failure (by omega : 2 ≤ D n) (by omega : 2 ≤ n-D n)
        hpos hs he.le hc x hx))

end LogLoss

end CircularLaw
