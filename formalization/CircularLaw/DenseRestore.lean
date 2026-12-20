import CircularLaw.DenseCenter

/-!
# Effect of the deterministic row sum on each shifted potential
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

variable {n d : ℕ} {c η : ℝ}

def scaled (c : ℝ) (s : RowSliceMatrix n d) : Matrix (Fin n) (Fin n) ℂ :=
  (c : ℂ)⁻¹ • sliceMatrix s

def diagonal (n : ℕ) (z : ℂ) (i : Fin n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun j => -z * (1 : Matrix (Fin n) (Fin n) ℂ) i j)

def shiftCost (n : ℕ) (z : ℂ) (η : ℝ) :=
  Real.log ((η + (‖z‖ + n))/η)

theorem scaled_sum (x : RowSliceMatrix n d) (c : ℝ) (z : ℂ) (i : Fin n) :
    ∑ k, (scaled c x - z • 1) i k = -z + (c : ℂ)⁻¹ * d := by
  simp only [scaled, sliceMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, row_sum]
  simp [Matrix.one_apply, sub_eq_neg_add]

theorem offset_eq (x : RowSliceMatrix n d) (c : ℝ) (z : ℂ) (i k : Fin n) :
    (scaled c x - z • 1) i k = centered c (diagonal n z) x i k +
      (c : ℂ)⁻¹ * ((d : ℂ)/n) := by
  simp [scaled, sliceMatrix, centered, row, diagonal, rowSliceEuclideanRow,
    bernoulliMeanVector, rowBernoulliParameter_coe]
  ring

theorem restore (x : RowSliceMatrix n d) (hn : 0 < n) (hdn : d ≤ n)
    (hc : 1 ≤ c) (hη : 0 < η) (z : ℂ) :
    |regularizedRowPotential (scaled c x - z • 1) η -
      regularizedRowPotential (centered c (diagonal n z) x) η| ≤ shiftCost n z η := by
  let r := (c : ℂ)⁻¹ * ((d : ℂ)/n)
  have hnn : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr : (n : ℂ) * r = (c : ℂ)⁻¹ * d := by
    unfold r
    rw [mul_left_comm, mul_div_cancel₀ _ hnn]
  have hb (i : Fin n) : ∑ k, centered c (diagonal n z) x i k = -z := by
    have hh := scaled_sum x c z i
    simp_rw [offset_eq x c z i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    exact add_right_cancel (hh.trans (congrArg (-z + ·) hr.symm))
  refine center_error hn _ _ (-z) r hb (offset_eq x c z) hη ?_ ?_
  · rw [norm_neg]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · rw [hr]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ c), Complex.norm_natCast]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (by positivity)
      (inv_le_one_of_one_le₀ hc)).trans (Nat.cast_le.mpr hdn))

def potential (z : ℂ) (η c : ℝ) (x : RowSliceMatrix n d) :=
  regularizedRowPotential (scaled c x - z • 1) η

def totalCost (n d a : ℕ) (z : ℂ) (η : ℝ) :=
  shiftCost n z η + n * compareCost n d a η + shiftCost n z η

theorem raw_compare {a : ℕ} (ha : 4 ≤ a) (had : a ≤ d) (hdn : 2*d ≤ n) (hη : 0 < η)
    (z : ℂ) :
    finiteMean (fun x : Sample n d a =>
      |potential z η (bulkRoot n d) (fun i => (x i).1) -
      potential z η (Real.sqrt a) (fun i => (x i).2)|) ≤ totalCost n d a z η := by
  have hn : 0 < n := by omega
  letI : Nonempty (RowSlice n d) := rowSlice_nonempty (by omega)
  letI : Nonempty (RowSlice n a) := rowSlice_nonempty (by omega)
  have ha' : 2 ≤ Real.sqrt a := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    norm_num
    exact_mod_cast ha
  have hb : 1 ≤ bulkRoot n d := le_trans (by linarith)
    (root_lower (by omega : 0 < a) had hdn)
  let v := diagonal n z
  let f (x : Sample n d a) := regularizedRowPotential
    (centered (bulkRoot n d) v (fun i => (x i).1)) η
  let g (x : Sample n d a) := regularizedRowPotential
    (centered (Real.sqrt a) v (fun i => (x i).2)) η
  have h (x : Sample n d a) :
      |potential z η (bulkRoot n d) (fun i => (x i).1) -
        potential z η (Real.sqrt a) (fun i => (x i).2)| ≤
      shiftCost n z η + |f x - g x| + shiftCost n z η := by
    refine (abs_sub_le _ (g x) _).trans (add_le_add ((abs_sub_le _ (f x) _).trans
      (add_le_add (restore _ hn (by omega) hb hη z) le_rfl)) ?_)
    rw [abs_sub_comm]
    exact restore _ hn (by omega) (by linarith) hη z
  refine (finiteMean_mono h).trans ?_
  rw [finiteMean_add, finiteMean_add, finiteMean_const]
  exact add_le_add (add_le_add le_rfl (full_hybrid (by omega) had hdn hη v)) le_rfl

end Dense

end CircularLaw
