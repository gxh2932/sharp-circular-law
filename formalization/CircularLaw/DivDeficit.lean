import CircularLaw.DivPrefixValues

/-!
# A regularized deficit that controls the number of small singular values
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

def soft (η s : ℝ) := (1/2 : ℝ) * Real.log (η^2 + s^2)

theorem soft_mono {η s t : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (h : s ≤ t) :
    soft η s ≤ soft η t := by
  unfold soft
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by gcongr)) (by norm_num)

theorem log_le_soft {η : ℝ} (hη : 0 < η) (s : ℝ) : Real.log η ≤ soft η s := by
  simpa only [soft, delta, add_comm (s^2), sub_nonneg] using delta_nonneg s hη

theorem soft_small {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (h : s ≤ η) :
    soft η s ≤ Real.log η + 1 := by
  have h1 := delta_upper hη hη
  rw [div_self hη.ne'] at h1
  exact (soft_mono hη hs h).trans (by unfold soft; unfold delta at h1; linarith)

theorem delta_antitone {η s t : ℝ} (hs : 0 < s) (h : s ≤ t) :
    delta η t ≤ delta η s := by
  have ht := hs.trans_le h
  have he := Real.log_le_log
    (show 0 < (η^2 + t^2) * s^2 by positivity)
    (show (η^2 + t^2) * s^2 ≤ (η^2 + s^2) * t^2 by
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le h 2) (sq_nonneg η)])
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at he
  norm_num at he
  unfold delta
  linarith

variable {n m r : ℕ} {η : ℝ}

def deficit (A : Matrix (Fin n) (Fin m) ℂ) (r : ℕ) (η : ℝ) :=
  ∑ i ∈ Finset.range r, delta η (sv A i)

theorem deficit_adj (A : Matrix (Fin n) (Fin m) ℂ) (hr : r ≤ n) (hr' : r ≤ m) :
    deficit A r η = deficit Aᴴ r η := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [sv_adj A (h.trans_le hr) (h.trans_le hr')]

theorem deficit_row {B : Matrix (Fin (n+1)) (Fin m) ℂ} (hr : r ≤ n)
    (ha : Active (B.submatrix Fin.castSucc id) r) :
    deficit B r η ≤ deficit (B.submatrix Fin.castSucc id) r η := by
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  exact delta_antitone (ha i h) (sv_row B (h.trans_le hr))

theorem deficit_init {A : Matrix (Fin n) (Fin m) ℂ} (hη : 0 < η)
    {a : ℝ} (ha : 0 < a) (h : ∀ i < r, a ≤ sv A i) :
    deficit A r η ≤ r * (η / a) := by
  calc
    _ ≤ ∑ _i ∈ Finset.range r, η / a := by
      apply Finset.sum_le_sum
      intro i hi
      have hv := h i (Finset.mem_range.mp hi)
      exact (delta_antitone ha hv).trans (delta_upper hη ha)
    _ = _ := by simp

theorem deficit_succ (A : Matrix (Fin n) (Fin m) ℂ) :
    deficit A (r+1) η = deficit A r η + delta η (sv A r) :=
  Finset.sum_range_succ _ _

theorem deficit_lower {A : Matrix (Fin n) (Fin m) ℂ} (hη : 0 < η) (ha : Active A r)
    {i : ℕ} (hi : i < r) :
    ((r : ℝ) - i) * (Real.log η - Real.log (sv A i)) ≤ deficit A r η := by
  let I := Finset.Ico i r
  have hsize : (I.card : ℝ) = r - (i : ℝ) := by
    rw [show I.card = r-i by simp [I], Nat.cast_sub hi.le]
  rw [← hsize, ← nsmul_eq_mul, ← Finset.sum_const]
  refine le_trans (b := ∑ j ∈ I, delta η (sv A j)) (Finset.sum_le_sum ?_) ?_
  · intro j hj
    obtain ⟨hij,hjr⟩ := Finset.mem_Ico.mp hj
    exact sub_le_sub (log_le_soft hη _) (Real.log_le_log (ha j hjr) (sv_antitone A hij))
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun _ hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    · exact fun j hj _ => delta_nonneg η (ha j (Finset.mem_range.mp hj))

end Divergent

end CircularLaw
