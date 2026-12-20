import CircularLaw.DenseFullTail
import CircularLaw.SparseCriterion

/-!
# The exact degree criterion for independent uniform row slices at every density
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

open scoped ENNReal

namespace Dense

theorem complement_tail {n : ℕ} (d : ℕ → ℕ) (hd : d n ≤ n) (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) (h : 2/(n : ℝ) ≤ ε/2) :
    circularTail d ε n ≤ circularTail (fun m => min (d m) (m-d m)) (ε/2) n := by
  unfold circularTail
  dsimp only
  rcases le_total (d n) (n-d n) with hsmall | hlarge
  · rw [min_eq_left hsmall]
    exact uniformProbability_mono fun _ hx =>
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith : ε/2 ≤ ε)) hx
  · rw [min_eq_right hlarge]
    refine le_trans ?_ (uniformProbability_reindex (complement hd) _).le
    apply uniformProbability_mono
    intro x hx
    by_contra hno
    have he := (complement_distance hd hn x).trans (add_le_add
      (ENNReal.ofReal_le_ofReal h) (le_of_not_gt hno))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at he
    exact (not_lt.mpr he) hx

end Dense

/-- For each fixed nonzero shift, the shifted determinant is nonzero with
probability tending to one, and its normalized logarithm converges to the
disk potential. The explicit zero event removes any convention for log zero. -/
theorem shifted_log_determinant_limit (d : ℕ → ℕ)
    (h : Tendsto (fun n => min (d n) (n-d n)) atTop atTop)
    (z : ℂ) (hz : z ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
      (normalizedMatrix x - z • 1).det = 0 ∨
      ε < |normalizedLogDeterminant (normalizedMatrix x) z - circularLogPotential z|))
      atTop (𝓝 0) :=
  Dense.full_tail d h hz hε

/-- Sufficiency at arbitrary densities. Eventual validity follows from divergence
of the smaller of the numbers of ones and zeros per row. -/
theorem divergent_min_circular_law (d : ℕ → ℕ)
    (h : Tendsto (fun n => min (d n) (n-d n)) atTop atTop) : CircularConvergence d := by
  have hh := Dense.half_law _ h (Eventually.of_forall fun n => by omega)
  intro ε hε
  have he : 0 < ε/2 := by positivity
  have ht : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _) ?_ (hh _ he)
  filter_upwards [h.eventually_gt_atTop 0, ht.eventually (gt_mem_nhds he)] with n hn hl
  exact Dense.complement_tail d (by omega) (by omega) hε hl.le

/-- The independent row-slice circular law holds exactly when the smaller of the
numbers of ones and zeros in each row tends to infinity. -/
theorem circular_law_iff (d : ℕ → ℕ) (hv : ∀ᶠ n in atTop, d n ≤ n) :
    CircularConvergence d ↔ Tendsto (fun n => min (d n) (n - d n)) atTop atTop :=
  ⟨circular_law_necessary d hv, divergent_min_circular_law d⟩

/-- Equivalent formulation separating the two endpoint obstructions. -/
theorem circular_law_iff_both (d : ℕ → ℕ) (hv : ∀ᶠ n in atTop, d n ≤ n) :
    CircularConvergence d ↔ Tendsto d atTop atTop ∧
      Tendsto (fun n => n - d n) atTop atTop := by
  rw [circular_law_iff d hv]
  constructor
  · intro h
    exact ⟨tendsto_atTop_mono (fun _ => min_le_left _ _) h,
      tendsto_atTop_mono (fun _ => min_le_right _ _) h⟩
  · rintro ⟨hd,hc⟩
    apply tendsto_atTop.2
    intro m
    filter_upwards [hd.eventually_ge_atTop m, hc.eventually_ge_atTop m] with n h1 h2
    exact le_min h1 h2

end CircularLaw
