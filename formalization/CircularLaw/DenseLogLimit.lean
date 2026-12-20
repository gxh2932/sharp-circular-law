import CircularLaw.DenseTransfer

/-!
# The normalized logarithmic determinant at any divergent degree up to half density
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

set_option maxHeartbeats 800000

variable {d : ℕ → ℕ} {z : ℂ}

theorem pair_limit (hd : Tendsto d atTop atTop) (hhf : ∀ᶠ n in atTop, 2*d n ≤ n) (hz : z ≠ 0) :
    UniformLimit (Ω := fun n => Sample n (d n) (anchor d n))
      (fun n x => potential z (level (d n)) (bulkRoot n (d n)) (fun i => (x i).1) / n)
      (circularLogPotential z) := by
  apply transfer (g := fun n x => potential z (level (d n)) (Real.sqrt (anchor d n))
    (fun i => (x i).2) / n)
  · intro ε hε
    refine (ref_potential_limit hd hhf hz ε hε).congr' ?_
    filter_upwards [hhf] with n hn
    exact (second_marginal (by omega : d n ≤ n) (fun x : RowSliceMatrix n (anchor d n) =>
      ε < |potential z (level (d n)) (Real.sqrt (anchor d n)) x / n - circularLogPotential z|)).symm
  intro ε hε
  have hh := (total_rate hd hhf z).div_const ε
  rw [zero_div] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _) ?_ hh
  filter_upwards [hhf, (anchor_diverges hd).eventually_ge_atTop 4,
    hd.eventually_gt_atTop 0] with n hn ha hn'
  let f := fun x : Sample n (d n) (anchor d n) =>
      potential z (level (d n)) (bulkRoot n (d n)) (fun i => (x i).1)
  let g := fun x : Sample n (d n) (anchor d n) =>
      potential z (level (d n)) (Real.sqrt (anchor d n)) (fun i => (x i).2)
  have he := raw_compare ha (min_le_left _ _) hn (level_pos hn') z
  refine (finite_uniform_markov _ (fun x => |f x - g x| * (n : ℝ)⁻¹)
    hε (fun _ => by positivity) ?_).trans ?_
  · intro x hx
    rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), div_eq_mul_inv] at hx
    exact hx.le
  · rw [finiteMean_mul_const, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right he (by positivity)) hε.le

theorem potential_limit (hd : Tendsto d atTop atTop) (hhf : ∀ᶠ n in atTop, 2*d n ≤ n) (hz : z ≠ 0) :
    UniformLimit (Ω := fun n => RowSliceMatrix n (d n))
      (fun n x => potential z (level (d n)) (bulkRoot n (d n)) x / n)
      (circularLogPotential z) := by
  intro ε hε
  refine (pair_limit hd hhf hz ε hε).congr' ?_
  filter_upwards [anchor_half hhf] with n hn
  exact first_marginal (by omega : anchor d n ≤ n) (fun x : RowSliceMatrix n (d n) =>
    ε < |potential z (level (d n)) (bulkRoot n (d n)) x / n - circularLogPotential z|)

theorem log_limit (hd : Tendsto d atTop atTop) (hhf : ∀ᶠ n in atTop, 2*d n ≤ n) (hz : z ≠ 0) :
    VaryingConvergesInProbability (fun n => rowSliceMatrixLaw n (d n))
      (fun _ rows => normalizedLogDeterminant (normalizedMatrix rows) z)
      (circularLogPotential z) := by
  have hu : UniformLimit (Ω := fun n => RowSliceMatrix n (d n))
      (fun _ x => normalizedLogDeterminant (normalizedMatrix x) z)
      (circularLogPotential z) := by
    apply transfer (potential_limit hd hhf hz)
    intro ε hε
    simp_rw [abs_sub_comm (normalizedLogDeterminant _ _)]
    exact gap_limit hd hhf (root_normalizer hd hhf) hz (Eventually.of_forall fun _ => le_rfl) hε
  intro ε hε
  exact (hu ε hε).congr' (Eventually.of_forall fun _ => (finiteUniformMeasure_real _).symm)

end Dense

end CircularLaw
