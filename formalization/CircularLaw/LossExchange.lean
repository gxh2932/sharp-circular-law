import CircularLaw.LossHalf

/-!
# One exchanged eigenvalue and one column direction in the complement
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace LogLoss

open Divergent Dense

variable {n d : ℕ} {r ε : ℝ} {z : ℂ}

theorem regularized_exchange (hd : 2 ≤ d) (hc : 2 ≤ n-d) (hr : 0 < r)
    (x : RowSliceMatrix n d) (z : ℂ) :
    |regularizedRowPotential (normalizedMatrix x - z • 1) r -
      regularizedRowPotential (normalizedMatrix (complement (by omega : d ≤ n) x) -
        (-z) • 1) r| ≤ shiftCost n z r := by
  have hv : d ≤ n := by omega
  have hn : 0 < n := by omega
  let u := (Real.sqrt (bulkScaleSq n d) : ℂ)⁻¹
  let B := normalizedMatrix (complement hv x) - (-z) • 1
  have hg : regularizedRowPotential B r = regularizedRowPotential (-B) r :=
    gram_eq _ _ hr (by simp)
  have hb (i : Fin n) : ∑ k, (-B) i k = -(z + rowRoot n (n-d)) := by
    simp only [Matrix.neg_apply, Finset.sum_neg_distrib]
    congr 1
    exact (scaled_sum (complement hv x) (Real.sqrt (bulkScaleSq n (n-d))) (-z) i).trans
      (by rw [neg_neg]; rfl)
  have he (i j : Fin n) : (normalizedMatrix x - z • 1) i j = (-B) i j + u := by
    simp only [B,normalizedMatrix,complement_scale hv hn, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, complement_entries, u]
    ring
  have hu : -(z + rowRoot n (n-d)) + n*u = -z + rowRoot n d := by
    rw [rowRoot,rowRoot,complement_scale hv hn,Nat.cast_sub hv]
    unfold u
    ring
  rw [hg]
  refine center_error hn _ _ _ _ hb he hr ?_ ?_
  · rw [norm_neg]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      (rowRoot_bounds hc (by omega : n-d+2 ≤ n)).2)
  · rw [hu]
    apply (norm_add_le _ _).trans
    rw [norm_neg]
    exact add_le_add le_rfl (rowRoot_bounds hd (by omega : d+2 ≤ n)).2

theorem complement_failure (hd : 2 ≤ d) (hc : 2 ≤ n-d) (hr : 0 < r)
    (h : ‖z‖+1 ≤ Real.sqrt (min d (n-d) : ℕ)) (he : Real.log (2*(n : ℝ))/n ≤ ε/4)
    (ht : shiftCost n z r / n ≤ ε/4)
    (x : RowSliceMatrix n d) (hx : fails z r ε x) :
    fails (-z) r (ε/4) (complement (by omega : d ≤ n) x) := by
  have hv : d ≤ n := by omega
  have hN : 0 < n := by omega
  have h1 := rowRoot_bounds hd (by omega : d+2 ≤ n)
  have h2 := rowRoot_bounds hc (by omega : (n-d)+2 ≤ n)
  have ha := root_distance (n := n) (z := z) (a := rowRoot n d)
    (h.trans ((Real.sqrt_le_sqrt (Nat.cast_le.mpr (min_le_left d (n-d)))).trans h1.1)) h1.2
  have hb : 1 ≤ ‖z - (-rowRoot n (n-d))‖ ∧ ‖z - (-rowRoot n (n-d))‖ ≤ 2*(n : ℝ) := by
    apply root_distance
    · rw [norm_neg]
      exact h.trans ((Real.sqrt_le_sqrt (Nat.cast_le.mpr (min_le_right d (n-d)))).trans h2.1)
    · rw [norm_neg]
      exact h2.2
  by_contra hno
  obtain ⟨hp,hgap⟩ := log_exchange (complement_product hv hN x z)
    (norm_pos_iff.mpr (fun h0 => hno (Or.inl h0))) ha hb
  refine gap_compare hno (norm_pos_iff.mp hp) ?_ ?_ hx
  · rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact (div_le_div_of_nonneg_right (regularized_exchange hd hc hr x z) (by positivity)).trans ht
  · rw [sub_div]
    exact hgap.trans he

end LogLoss

end CircularLaw
