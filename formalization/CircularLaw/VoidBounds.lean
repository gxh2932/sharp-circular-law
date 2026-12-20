import CircularLaw.VoidMoments

/-!
# Finite bounds on empty columns and a direct singularity witness
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace Void

open Divergent

variable {n d : ℕ}

theorem upper (hn : 0 < n) (hd : d ≤ n) :
    expected n d ≤ Real.exp (Real.log n - d) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (d : ℝ)/n ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hd)
  have he : 1 - (d : ℝ)/n ≤ Real.exp (-(d : ℝ)/n) := by
    rw [neg_div]
    linarith [Real.add_one_le_exp (-((d : ℝ)/n))]
  unfold expected chance
  calc
    _ ≤ (n : ℝ) * Real.exp (-(d : ℝ)/n)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) he _) hn'.le
    _ = _ := by
      rw [← Real.exp_nat_mul, Real.exp_sub, Real.exp_log hn', show (n : ℝ)*(-d/n) = -d by
        field_simp, Real.exp_neg, div_eq_mul_inv]

theorem elementary {x : ℝ} (h : x ≤ 1/2) : Real.exp (-(x + 2*x^2)) ≤ 1-x := by
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith : 0 ≤ 1-x))
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

theorem lower (hn : 0 < n) (hd : 2*d ≤ n) :
    Real.exp (Real.log n - d - 2*(d : ℝ)^2/n) ≤ expected n d := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (d : ℝ)/n ≤ 1/2 := by
    rw [div_le_div_iff₀ hn' (by norm_num),one_mul,mul_comm]
    exact_mod_cast hd
  unfold expected chance
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le (elementary h) n) hn'.le)
  rw [← Real.exp_nat_mul]
  rw [show Real.log n - d - 2*(d : ℝ)^2/n =
    Real.log n + n*(-((d : ℝ)/n + 2*((d : ℝ)/n)^2)) by field_simp; ring,
    Real.exp_add,Real.exp_log hn']

theorem deviation (hn : 0 < n) (hd : d ≤ n) (hμ : 0 < expected n d) {ε : ℝ} (hε : 0 < ε) :
    uniformProbability (fun x : RowSliceMatrix n d =>
      ε * expected n d ≤ |((flat 0 x).card : ℝ) - expected n d|) ≤
      (1 / ε^2) / expected n d := by
  refine (finite_uniform_markov _ (fun x => (((flat 0 x).card : ℝ)-expected n d)^2)
    (a := (ε * expected n d)^2) (by positivity) (fun _ => sq_nonneg _) ?_).trans ?_
  · intro x hx
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hx 2
  · exact (div_le_div_of_nonneg_right (variance hn hd) (by positivity)).trans_eq
      (by field_simp)

theorem invertible_bound (hn : 0 < n) (hd : d ≤ n) (hμ : 0 < expected n d) :
    uniformProbability (fun x : RowSliceMatrix n d => (normalizedMatrix x).det ≠ 0) ≤
      1 / expected n d := by
  have h := deviation hn hd hμ zero_lt_one
  rw [one_pow,div_one] at h
  refine (uniformProbability_mono ?_).trans h
  intro x hx
  have hz : flat 0 x = ∅ := by
    by_contra h
    obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr h
    apply hx
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    have hj' : rowEntry (x i) j = 0 := (Finset.mem_filter.mp hj).2 i
    simp [normalizedMatrix, sliceMatrix, hj']
  simp [hz,abs_of_pos hμ]

theorem has_void (hd : d ≤ n) :
    uniformProbability (fun x : RowSliceMatrix n d => (flat 0 x).Nonempty) ≤ expected n d := by
  apply (finite_uniform_markov _ (fun x => ((flat 0 x).card : ℝ)) zero_lt_one
    (fun _ => by positivity) ?_).trans_eq
  · rw [mean hd,div_one]
  · intro x hx
    change 1 ≤ ((flat 0 x).card : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr hx)

end Void

end CircularLaw
