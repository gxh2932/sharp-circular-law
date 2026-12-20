import CircularLaw.VoidRate

/-!
# Zero columns at the logarithmic threshold coexist with the sharp circular law
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

open Divergent

/-- The exact expectation is asymptotic to n exp(-d) below the logarithmic window. -/
theorem zero_column_expectation (d : ℕ → ℕ)
    (h : Tendsto (fun n : ℕ => Real.log n - (d n : ℝ)) atTop atTop) :
    Tendsto (fun n => finiteMean (fun x : RowSliceMatrix n (d n) =>
      ((flat 0 x).card : ℝ)) / ((n : ℝ) * Real.exp (-(d n : ℝ)))) atTop (𝓝 1) := by
  apply (Void.asymptotic h).congr'
  filter_upwards [Void.log_range h] with n hn
  rw [Void.mean (by omega : d n ≤ n)]

/-- Below the window the empty-column count concentrates relative to its mean. -/
theorem zero_column_concentration (d : ℕ → ℕ)
    (h : Tendsto (fun n : ℕ => Real.log n - (d n : ℝ)) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
      ε * Void.expected n (d n) ≤ |((flat 0 x).card : ℝ) - Void.expected n (d n)|))
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _) ?_
    ((tendsto_const_nhds (x := 1/ε^2)).div_atTop (Void.grows h))
  filter_upwards [Void.log_range h,(Void.grows h).eventually_gt_atTop 0] with n hn hμ
  exact Void.deviation hn.1 (by omega) hμ hε

/-- The number of empty columns tends to infinity in probability. -/
theorem many_zero_columns (d : ℕ → ℕ)
    (h : Tendsto (fun n : ℕ => Real.log n - (d n : ℝ)) atTop atTop) (K : ℕ) :
    Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
      (flat 0 x).card ≤ K)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _) ?_
    (zero_column_concentration d h (1/2) (by norm_num))
  filter_upwards [(Void.grows h).eventually_ge_atTop (2 * (K : ℝ))] with n hμ
  apply uniformProbability_mono
  intro x hx
  have ht : ((flat 0 x).card : ℝ) ≤ K := by exact_mod_cast hx
  exact le_trans (by linarith) (neg_le_abs _)

/-- For all valid divergent degrees, empty columns occupy a vanishing fraction. -/
theorem zero_column_fraction (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hv : ∀ᶠ n in atTop, d n ≤ n) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
      ε * n ≤ ((flat 0 x).card : ℝ))) atTop (𝓝 0) := by
  have he : Tendsto (fun n => Real.exp (-(d n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.comp hd))
  have hp := he.div_const ε
  rw [zero_div] at hp
  refine squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _) ?_ hp
  filter_upwards [hv,eventually_gt_atTop 0] with n h hn
  refine (finite_uniform_markov _ (fun x => ((flat 0 x).card : ℝ))
    (a := ε * n) (by positivity) (fun _ => by positivity) (fun _ hx => hx)).trans ?_
  rw [Void.mean h]
  apply (div_le_div_of_nonneg_right (Void.upper hn h) (by positivity : 0 ≤ ε * n)).trans_eq
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by positivity)]
  field_simp

/-- Above the window there are no empty columns with high probability.
This alone makes no claim about other sources of singularity. -/
theorem no_zero_columns_above_log (d : ℕ → ℕ) (hv : ∀ᶠ n in atTop, d n ≤ n)
    (h : Tendsto (fun n => (d n : ℝ) - Real.log n) atTop atTop) :
    Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
      (flat 0 x).Nonempty)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _) ?_
    (Void.decays hv h)
  exact hv.mono fun _ hn => Void.has_void hn

/-- In contrast to the fixed nonzero shift theorem, the unshifted matrix is
singular with high probability when log n - d tends to infinity. -/
theorem singular_below_log (d : ℕ → ℕ)
    (h : Tendsto (fun n : ℕ => Real.log n - (d n : ℝ)) atTop atTop) :
    Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
      (normalizedMatrix x).det ≠ 0)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _) ?_
    ((tendsto_const_nhds (x := 1)).div_atTop (Void.grows h))
  filter_upwards [Void.log_range h,(Void.grows h).eventually_gt_atTop 0] with n hn hμ
  exact Void.invertible_bound hn.1 (by omega) hμ

/-- Divergent degrees below the logarithmic window give a circular law and
singularity with high probability at the same time. -/
theorem singular_circular_law (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (h : Tendsto (fun n : ℕ => Real.log n - (d n : ℝ)) atTop atTop) :
    CircularConvergence d ∧ Tendsto (fun n => uniformProbability
      (fun x : RowSliceMatrix n (d n) => (normalizedMatrix x).det ≠ 0)) atTop (𝓝 0) :=
  ⟨divergent_below_log_circular_law d hd ((Void.log_range h).mono fun _ hn => hn.2.1),
    singular_below_log d h⟩

end CircularLaw
