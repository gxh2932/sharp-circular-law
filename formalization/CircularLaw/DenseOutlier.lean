import CircularLaw.DenseComplement
import CircularLaw.DenseLogTail

/-!
# Deterministic logarithmic cost of the exchanged eigenvalue
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace Dense

open Divergent

variable {n d : ℕ}

theorem valid_scale (hd : 2 ≤ d) (hc : d+2 ≤ n) : 1 ≤ bulkScaleSq n d := by
  have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hc' : (d : ℝ)+2 ≤ n := by exact_mod_cast hc
  have hn : 0 < (n : ℝ) := by linarith
  unfold bulkScaleSq
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) - 2 by linarith)
    (show 0 ≤ (n : ℝ) - d - 2 by linarith)]

theorem rowRoot_bounds (hd : 2 ≤ d) (hc : d+2 ≤ n) :
    Real.sqrt (d : ℝ) ≤ ‖rowRoot n d‖ ∧ ‖rowRoot n d‖ ≤ n := by
  have hv := valid_scale hd hc
  have h1 : 1 ≤ Real.sqrt (bulkScaleSq n d) := Real.one_le_sqrt.mpr hv
  have h2 : Real.sqrt (bulkScaleSq n d) ≤ Real.sqrt d := Real.sqrt_le_sqrt
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
  rw [rowRoot, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_natCast]
  constructor
  · rw [le_inv_mul_iff₀ (by linarith : 0 < Real.sqrt (bulkScaleSq n d))]
    have h := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (d : ℝ))
    simpa only [← sq, Real.sq_sqrt (Nat.cast_nonneg _)] using h
  · exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ h1)).trans
      (Nat.cast_le.mpr (by omega))

theorem root_distance {a z : ℂ} (ha : ‖z‖ + 1 ≤ ‖a‖) (hb : ‖a‖ ≤ n) :
    1 ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ 2*(n : ℝ) := by
  have ht := norm_sub_le_norm_sub_add_norm_sub a z 0
  rw [sub_zero, sub_zero, norm_sub_rev a z] at ht
  constructor
  · linarith
  · exact (norm_sub_le _ _).trans (by linarith)

theorem complement_product (hd : d ≤ n) (hn : 0 < n) (x : RowSliceMatrix n d) (z : ℂ) :
    ‖(normalizedMatrix x - z • 1).det‖ * ‖z - (-rowRoot n (n-d))‖ =
    ‖(normalizedMatrix (complement hd x) - (-z) • 1).det‖ * ‖z - rowRoot n d‖ := by
  have h := congrArg (fun t : Multiset ℂ => (t.map (fun w => ‖z-w‖)).prod)
    (complement_roots hd hn x)
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_singleton,
    Multiset.prod_singleton, ← shifted_norm_det_eq_characteristic_product] at h
  have he : -normalizedMatrix (complement hd x) - z • 1 =
      -(normalizedMatrix (complement hd x) - (-z) • 1) := by rw [neg_smul]; abel
  rw [he, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h
  exact h

theorem log_exchange {x y a b : ℝ} (h : x*b = y*a) (hy : 0 < y)
    (ha : 1 ≤ a ∧ a ≤ 2*n) (hb : 1 ≤ b ∧ b ≤ 2*n) :
    0 < x ∧ |Real.log x / n - Real.log y / n| ≤ Real.log (2*(n : ℝ))/n := by
  have h1 : 0 < a := by linarith [ha.1]
  have h2 : 0 < b := by linarith [hb.1]
  have hx : 0 < x := pos_of_mul_pos_left (h.symm ▸ mul_pos hy h1 : 0 < x*b) h2.le
  have he := congrArg Real.log h
  rw [Real.log_mul hx.ne' h2.ne',Real.log_mul hy.ne' h1.ne'] at he
  refine ⟨hx,?_⟩
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
    show Real.log x - Real.log y = Real.log a - Real.log b by linarith]
  exact div_le_div_of_nonneg_right (by
    simpa using abs_log_sub_log_le_range zero_lt_one ha.1 hb.1 ha.2 hb.2)
    (Nat.cast_nonneg _)

end Dense

end CircularLaw
