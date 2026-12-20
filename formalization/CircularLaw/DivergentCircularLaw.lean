import CircularLaw.DenseHalf

/-!
# Circular law throughout the divergent sparse regime
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

/-- Independent uniform fixed-cardinality rows have the circular law for every
divergent sparse degree. No monotonicity or logarithmic lower bound is required. -/
theorem sparse_divergent_circular_law (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop) (hs : SparseDegrees d) : CircularConvergence d := by
  apply Dense.half_law d hd
  unfold SparseDegrees at hs
  filter_upwards [eventually_gt_atTop 0, hs.eventually (gt_mem_nhds
    (by norm_num : (0 : ℝ) < 1/2))] with n hn h
  have h' := (div_lt_iff₀ (by positivity : 0 < (n : ℝ))).mp h
  exact_mod_cast (show 2 * (d n : ℝ) ≤ n by linarith)

end CircularLaw
