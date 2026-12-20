import CircularLaw.DivReduction
import CircularLaw.DivRankConcentration
import CircularLaw.NormalizedLogPowerSums

/-!
# Ranks, thresholds, and summable costs for the divergent-degree range
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

def firstRank (n : ℕ) := ⌈(n : ℝ) ^ (3/4 : ℝ)⌉₊
def bulkRank (n d : ℕ) := hermitizationDeletionCount n d (1/8)
def rankCost (n k : ℕ) := Real.sqrt ((n : ℝ) / k)
def threshold (n d k : ℕ) := bulk d * Real.exp (-rankCost n k)
def target (n d k : ℕ) := if k < bulkRank n d then threshold n d k else bulk d
def terminalCost (n : ℕ) := 4000000000 * Real.log (n : ℝ) ^ 5
def tailCost (n d : ℕ) := (firstRank n : ℝ) * terminalCost n / n +
  2 * Real.sqrt ((bulkRank n d : ℝ) / n)

theorem rankCost_nonneg (n k : ℕ) : 0 ≤ rankCost n k := Real.sqrt_nonneg _
theorem terminalCost_nonneg (n : ℕ) : 0 ≤ terminalCost n :=
  mul_nonneg (by norm_num) (pow_nonneg (Real.log_natCast_nonneg _) _)

theorem threshold_pos {d : ℕ} (hd : 0 < d) (n k : ℕ) : 0 < threshold n d k :=
  mul_pos (bulk_pos hd) (Real.exp_pos _)

theorem threshold_le {d : ℕ} (hd : 0 < d) (n k : ℕ) :
    threshold n d k ≤ target n d k := by
  rw [target]
  split
  · exact le_rfl
  · exact mul_le_of_le_one_right (bulk_pos hd).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (rankCost_nonneg n k)))

theorem log_threshold {d : ℕ} (hd : 0 < d) (n k : ℕ) :
    Real.log (threshold n d k) = Real.log (bulk d) - rankCost n k := by
  rw [threshold, Real.log_mul (bulk_pos hd).ne' (Real.exp_pos _).ne', Real.log_exp, sub_eq_add_neg]

theorem sum_rankCost (n q : ℕ) :
    (∑ i ∈ Finset.range q, rankCost n i) / n ≤ 2 * Real.sqrt ((q : ℝ) / n) := by
  have h0 : rankCost n 0 = 0 := by simp [rankCost]
  have h : (∑ i ∈ Finset.range q, rankCost n i) ≤
      Real.sqrt (n : ℝ) * (2 * Real.sqrt (q : ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_inverse_sqrt_nat_successors_le q)
      (Real.sqrt_nonneg _))
    apply le_trans (b := ∑ i ∈ Finset.range (q+1), rankCost n i)
    · rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (rankCost_nonneg n q)
    rw [Finset.sum_range_succ', h0, add_zero, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [rankCost, Real.sqrt_div (Nat.cast_nonneg n), div_eq_mul_inv]
  apply (div_le_div_of_nonneg_right h (Nat.cast_nonneg n)).trans_eq
  rw [Real.sqrt_div (Nat.cast_nonneg q), div_eq_mul_inv _ (Real.sqrt (n : ℝ)), ← Real.sqrt_div_self]
  ring

theorem bulkRank_limit {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hs : SparseDegrees d) :
    Tendsto (fun n => (bulkRank n (d n) : ℝ) / n) atTop (𝓝 0) :=
  hermitization_deletion_fraction_tendsto_zero d hd hs (by norm_num) (by norm_num)

theorem firstRank_bounds {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ (3/4 : ℝ) ≤ firstRank n ∧ (firstRank n : ℝ) ≤ 2 * (n : ℝ) ^ (3/4 : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := Real.one_le_rpow hn' (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have h := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ (3/4 : ℝ) by positivity)
  exact ⟨Nat.le_ceil _, by unfold firstRank; linarith only [hp,h]⟩

end Divergent

end CircularLaw
