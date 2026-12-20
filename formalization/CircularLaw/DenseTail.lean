import CircularLaw.DenseRates
import CircularLaw.DivSumTail

/-!
# A single bulk quantile and a polylogarithmic terminal loss suffice above the reference degree
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

variable {n d : ℕ}

def quantileCost (n : ℕ) := 2 * terminalCost n / (n : ℝ) ^ (1/12 : ℝ)

theorem quantileCost_limit : Tendsto quantileCost atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (Real.log (n : ℝ))^5 / (n : ℝ) ^ (1/12 : ℝ))
      atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast_mul, Function.comp_apply, Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((5 : ℕ) : ℝ) (s := 1/12) (by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ht.const_mul 8000000000
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  unfold quantileCost terminalCost
  ring

theorem terminal_fraction (hd : 0 < d) (hdn : d ≤ n) (hl : reference n ≤ d) :
    (bulkRank n d : ℝ) * terminalCost n / n ≤ 2 * terminalCost n / (n : ℝ) ^ (1/12 : ℝ) := by
  have hn : 0 < n := by omega
  have hp : 0 < (n : ℝ) := by positivity
  have hr : ridge d ≤ n := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine (Real.rpow_le_rpow (by positivity : 0 ≤ (d : ℝ)) (Nat.cast_le.mpr hdn)
      (by norm_num : (0 : ℝ) ≤ 1/8)).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/8 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hq : (bulkRank n d : ℝ) ≤ 2 * n / (n : ℝ) ^ (1/12 : ℝ) :=
    (hermitizationDeletionCount_upper hd (1/8) hr).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (high_ridge hn hl))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq (terminalCost_nonneg _))
    hp.le).trans_eq ?_
  field_simp

theorem loss_high {A : Matrix (Fin n) (Fin n) ℂ}
    (hd : 0 < d) (hdn : d ≤ n) (hl : reference n ≤ d) (hn : 1 ≤ Real.log n)
    (hMin : ¬squareSmallestSingularFailure A (terminalRadius n))
    (hQ : Above A (bulkRank n d) (bulk d)) :
    meanLoss A (bulk d) ≤ 2 * terminalCost n / (n : ℝ) ^ (1/12 : ℝ) := by
  have hq : bulkRank n d ≤ n := hermitizationDeletionCount_le_dimension hd (by norm_num)
  let f := fun i => loss (bulk d) (sv A i)
  have he : meanLoss A (bulk d) = (∑ i ∈ Finset.range n, f (n-1-i)) / n := by
    rw [Finset.sum_range_reflect, ← Fin.sum_univ_eq_sum_range, meanLoss, finiteMean, Fintype.card_fin]
    simp only [f, sv_sq]
  have hz : ∀ i ∈ Finset.Ico (bulkRank n d) n, f (n-1-i) = 0 := by
    intro i hi
    obtain ⟨hi,hi'⟩ := Finset.mem_Ico.mp hi
    exact loss_zero (bulk_pos hd) (hQ (n-1-i) (by omega))
  rw [he, ← Finset.sum_range_add_sum_Ico _ hq, Finset.sum_eq_zero hz, add_zero]
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (terminal_fraction hd hdn hl)
  rw [← nsmul_eq_mul, ← Finset.card_range (bulkRank n d), ← Finset.sum_const]
  simp only [Finset.card_range]
  apply Finset.sum_le_sum
  intro i hi
  have hh := Finset.mem_range.mp hi
  apply loss_terminal hd hdn hn
  have hlt : n-1-i < n := by omega
  rw [sv_near _ hlt]
  exact le_of_not_gt (fun h => hMin ⟨⟨_,hlt⟩, h.le⟩)

end Dense

end CircularLaw
