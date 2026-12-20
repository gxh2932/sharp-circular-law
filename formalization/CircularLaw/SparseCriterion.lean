import CircularLaw.DivAtomObstruction

/-!
# The exact degree criterion for the sparse circular law
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

/-- Both ones and zeros per row must diverge for valid degree sequences. -/
theorem circular_law_necessary (d : ℕ → ℕ)
    (hv : ∀ᶠ n in atTop, d n ≤ n) (hc : CircularConvergence d) :
    Tendsto (fun n => min (d n) (n - d n)) atTop atTop :=
  Divergent.necessary hv hc

/-- At sparse density the circular law holds exactly when the row degree diverges. -/
theorem sparse_circular_law_iff (d : ℕ → ℕ) (hs : SparseDegrees d) :
    CircularConvergence d ↔ Tendsto d atTop atTop := by
  refine ⟨fun hc => ?_,fun hd => sparse_divergent_circular_law d hd hs⟩
  have hv : ∀ᶠ n in atTop, d n ≤ n := by
    unfold SparseDegrees at hs
    filter_upwards [hs.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with n he hn
    exact Nat.cast_le (α := ℝ) |>.mp ((div_lt_one (by positivity : (0:ℝ)<n)).mp he).le
  exact tendsto_atTop_mono (fun n => min_le_left _ _) (circular_law_necessary d hv hc)

/-- Every divergent sequence below log n eventually is included. -/
theorem divergent_below_log_circular_law (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hl : ∀ᶠ n in atTop, (d n:ℝ) ≤ Real.log n) : CircularConvergence d := by
  apply sparse_divergent_circular_law d hd
  apply sparse_degrees_of_log_power_upper d 1
  filter_upwards [hl] with n hn
  simpa using hn

end CircularLaw
