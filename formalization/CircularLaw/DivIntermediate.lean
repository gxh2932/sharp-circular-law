import CircularLaw.DivSumTail

/-!
# An explicit pointwise rank estimate suffices for the circular law
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

def RankEstimates (d : ℕ → ℕ) (z : ℂ) : Prop :=
  ∀ᶠ n in atTop, ∀ k ∈ Finset.Icc (firstRank n) (bulkRank n (d n)),
    uniformProbability (fun x : RowSliceMatrix n (d n) =>
      ¬Above (fullShiftedSliceMatrix (z * (Real.sqrt (d n : ℝ) : ℂ)) x)
        k (target n (d n) k)) ≤ rankError n k

theorem loss_probability {α : Type*} [Fintype α] {n d : ℕ}
    (A : α → Matrix (Fin n) (Fin n) ℂ)
    (hd : 0 < d) (hdn : d ≤ n) (hn : 1 ≤ Real.log n) (hq : bulkRank n d < n)
    (h : ∀ k ∈ Finset.Icc (firstRank n) (bulkRank n d),
      uniformProbability (fun x => ¬Above (A x) k (target n d k)) ≤ rankError n k)
    {ε : ℝ} (hε : tailCost n d < ε) :
    uniformProbability (fun x => ε < meanLoss (A x) (bulk d)) ≤
      uniformProbability (fun x => squareSmallestSingularFailure (A x) (terminalRadius n)) +
        n * rankError n (firstRank n) := by
  let T := Finset.Icc (firstRank n) (bulkRank n d)
  let E := fun k x => ¬Above (A x) k (target n d k)
  refine le_trans (uniformProbability_mono
    (F := fun x => squareSmallestSingularFailure (A x) (terminalRadius n) ∨ ∃ k ∈ T, E k x) ?_) ?_
  · intro x hx
    by_contra! hbad
    have hInt : ∀ k ∈ T, Above (A x) k (target n d k) :=
      fun k hk => not_not.mp (hbad.2 k hk)
    exact (hx.trans_le (meanLoss_bound hd hdn hn hq hbad.1 hInt)).not_ge hε.le
  apply (uniformProbability_or_le _ _).trans
  apply add_le_add le_rfl
  apply (uniformProbability_finset_exists_le T E).trans
  calc
    _ ≤ ∑ _k ∈ T, rankError n (firstRank n) := by
      apply Finset.sum_le_sum
      intro k hk
      exact (h k hk).trans (rankError_mono (hd.trans_le hdn) le_rfl (Finset.mem_Icc.mp hk).1)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hT : T.card ≤ n := by simp only [T, Nat.card_Icc]; omega
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) (rankError_pos _ _).le

theorem tail_of_ranks {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hs : SparseDegrees d)
    {z : ℂ} (hz : z ≠ 0) (h : RankEstimates d z) : SliceTail d z := by
  intro ε hε
  have h0 := (minimum_limit hd hs hz).add rankError_limit
  rw [zero_add] at h0
  apply squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _) _ h0
  filter_upwards [h, (tailCost_zero hd hs).eventually (gt_mem_nhds hε),
    eventually_valid_bernoulli_degrees hd hs,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1,
    eventually_hermitization_deletion_valid d hd hs (by norm_num : (0 : ℝ) < 1/8)
      (by norm_num)] with n hR he hd' hn hq
  exact loss_probability _ hd'.1 hd'.2 hn hq.2.1 hR he

theorem circular_of_ranks (d : ℕ → ℕ) (hd : Tendsto d atTop atTop) (hs : SparseDegrees d)
    (h : ∀ z : ℂ, z ≠ 0 → RankEstimates d z) : CircularConvergence d :=
  circular_of_tail d hd hs fun z hz => tail_of_ranks hd hs hz (h z hz)

end Divergent

end CircularLaw
