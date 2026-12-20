import CircularLaw.DenseGram

/-!
# Restoring the common row direction with one additional Gram row
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

variable {n : ℕ}

def flat (n : ℕ) (a : ℂ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun _ => a / (Real.sqrt n : ℂ))

theorem flat_norm (hn : 0 < n) (a : ℂ) : ‖flat n a‖ = ‖a‖ := by
  have h : ‖flat n a‖ ^ 2 = ‖a‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [flat, WithLp.ofLp_toLp, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (by positivity)
  nlinarith [norm_nonneg a, norm_nonneg (flat n a)]

theorem flat_gram (A : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) (i j : Fin n) :
    ((hybridInsertedRows Aᴴ (flat n a))ᴴ * hybridInsertedRows Aᴴ (flat n a)) i j =
      star a * a / n + ∑ k, A i k * star (A j k) := by
  rw [hybridInsertedRows, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows, Matrix.conjTranspose_conjTranspose, Matrix.add_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hybridCandidateRow, flat,
    Fintype.sum_unique, star_div₀, Complex.star_def, Complex.conj_ofReal,
    div_mul_div_comm, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

theorem flat_cancellation (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) ℂ)
    (b r : ℂ) (hb : ∀ i, ∑ k, B i k = b) (hr : ∀ i k, A i k = B i k + r) :
    (hybridInsertedRows Aᴴ (flat n b))ᴴ * hybridInsertedRows Aᴴ (flat n b) =
      (hybridInsertedRows Bᴴ (flat n (b+n*r)))ᴴ * hybridInsertedRows Bᴴ (flat n (b+n*r)) := by
  ext i j
  rw [flat_gram, flat_gram]
  have hs : (∑ k, star (B j k)) = star b := by rw [← star_sum, hb]
  simp only [hr, star_add, star_mul, star_natCast, add_mul, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hb, hs]
  have hnn : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hnn]
  ring

theorem center_error (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) ℂ)
    (b r : ℂ) (hb : ∀ i, ∑ k, B i k = b) (hr : ∀ i k, A i k = B i k + r)
    {η R : ℝ} (hη : 0 < η) (hbR : ‖b‖ ≤ R) (haR : ‖b+n*r‖ ≤ R) :
    |regularizedRowPotential A η - regularizedRowPotential B η| ≤ Real.log ((η+R)/η) := by
  exact appended_error A B hη _ _ (flat_cancellation hn A B b r hb hr)
    (by rwa [flat_norm hn]) (by rwa [flat_norm hn])

end Dense

end CircularLaw
