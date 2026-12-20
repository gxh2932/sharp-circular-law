import CircularLaw.DivTailRates

/-!
# Combining the minimum bound with the complete collection of intermediate estimates
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {n d k q : ℕ}

theorem sum_tail (f : ℕ → ℝ) (hk : k ≤ q) (hq : q ≤ n)
    (hK : ∀ i < k, f i ≤ terminalCost n)
    (hQ : ∀ i ∈ Finset.Ico k q, f i ≤ rankCost n i)
    (hZ : ∀ i ∈ Finset.Ico q n, f i = 0) :
    (∑ i ∈ Finset.range n, f i) / n ≤
      (k : ℝ) * terminalCost n / n + 2 * Real.sqrt ((q : ℝ) / n) := by
  rw [← Finset.sum_range_add_sum_Ico _ hq, Finset.sum_eq_zero hZ, add_zero,
    ← Finset.sum_range_add_sum_Ico _ hk, add_div]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (Finset.sum_le_sum (s := Finset.range k) (fun i hi => hK i (Finset.mem_range.mp hi))).trans_eq
      (by simp)
  · apply le_trans _ (sum_rankCost n q)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hQ).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · exact fun _ hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
    · exact fun i _ _ => rankCost_nonneg _ _

theorem loss_terminal (hd : 0 < d) (hdn : d ≤ n) (hn : 1 ≤ Real.log n)
    {s : ℝ} (h : terminalRadius n ≤ s) : loss (bulk d) s ≤ terminalCost n := by
  have hl := Real.log_le_log (terminal_pos n) h
  rw [terminalRadius, Real.log_exp] at hl
  rw [loss, log_bulk hd]
  apply max_le (terminalCost_nonneg n)
  have hL := Real.log_le_log (by positivity : 0 < (d : ℝ)) (Nat.cast_le.mpr hdn)
  unfold terminalCost
  linarith only [hl,hL,le_self_pow₀ hn (show (5 : ℕ) ≠ 0 by norm_num),hn]

theorem loss_threshold (hd : 0 < d) {s : ℝ} (h : target n d k ≤ s) :
    loss (bulk d) s ≤ rankCost n k := by
  have hl := Real.log_le_log (threshold_pos hd n k) ((threshold_le hd n k).trans h)
  rw [log_threshold hd] at hl
  exact max_le (rankCost_nonneg _ _) (by linarith)

theorem meanLoss_bound {A : Matrix (Fin n) (Fin n) ℂ}
    (hd : 0 < d) (hdn : d ≤ n) (hn : 1 ≤ Real.log n) (hq : bulkRank n d < n)
    (hMin : ¬squareSmallestSingularFailure A (terminalRadius n))
    (hInt : ∀ j ∈ Finset.Icc (firstRank n) (bulkRank n d), Above A j (target n d j)) :
    meanLoss A (bulk d) ≤ tailCost n d := by
  have hK := firstRank_le_bulkRank (hd.trans_le hdn) hd hdn
  let f := fun i => loss (bulk d) (sv A i)
  have he : meanLoss A (bulk d) = (∑ i ∈ Finset.range n, f (n-1-i)) / n := by
    rw [Finset.sum_range_reflect, ← Fin.sum_univ_eq_sum_range, meanLoss, finiteMean, Fintype.card_fin]
    simp only [f, sv_sq]
  rw [he]
  apply sum_tail _ hK hq.le
  · intro i hi
    apply loss_terminal hd hdn hn
    have hh : n-1-i < n := by omega
    rw [sv_near _ hh]
    exact le_of_not_gt (fun h => hMin ⟨⟨_,hh⟩, h.le⟩)
  · intro i hi
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
    exact loss_threshold hd (hInt i (Finset.mem_Icc.mpr ⟨hl, hu.le⟩) _ (by omega))
  · intro i hi
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
    have h := hInt (bulkRank n d) (Finset.mem_Icc.mpr ⟨hK,le_refl _⟩) (n-1-i) (by omega)
    rw [target, if_neg (lt_irrefl _)] at h
    exact loss_zero (bulk_pos hd) h

end Divergent

end CircularLaw
