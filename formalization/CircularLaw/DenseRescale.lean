import CircularLaw.DenseMoment
import CircularLaw.DivRidgeIncrement

/-!
# Exact normalized root-mean-square formula for centered fixed-weight rows
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

variable {n d : ℕ} {c η w : ℝ}

def row (c : ℝ) (u : EuclideanSpace ℂ (Fin n)) (s : RowSlice n d) :
    EuclideanSpace ℂ (Fin n) :=
  (c : ℂ)⁻¹ • (rowSliceEuclideanRow s -
    bernoulliMeanVector (Fin n) (rowBernoulliParameter n d)) + u

def offset (d : ℕ) (c : ℝ) (u : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  (c : ℂ) • u - bernoulliMeanVector (Fin n) (rowBernoulliParameter n d)

def rms (P : Matrix (Fin n) (Fin n) ℂ) (η : ℝ) (u : EuclideanSpace ℂ (Fin n)) (w : ℝ) :=
  Real.sqrt (η^2 + w * P.trace.re + matrixEuclideanQuadratic P u)

theorem quad_real (P : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (u : EuclideanSpace ℂ (Fin n)) :
    matrixEuclideanQuadratic P ((c : ℂ) • u) = c^2 * matrixEuclideanQuadratic P u := by
  rw [matrixEuclideanQuadratic, map_smul, inner_smul_left, inner_smul_right]
  simp [matrixEuclideanQuadratic, Complex.mul_re, pow_two, mul_assoc]

theorem distance_rescale (P : Matrix (Fin n) (Fin n) ℂ) (hc : 0 < c) (η : ℝ)
    (u : EuclideanSpace ℂ (Fin n)) (s : RowSlice n d) :
    regularizedDistance P (c*η) (offset d c u) (rowSliceEuclideanRow s) =
      c * Real.sqrt (η^2 + matrixEuclideanQuadratic P (row c u s)) := by
  have h : rowSliceEuclideanRow s + offset d c u = (c : ℂ) • row c u s := by
    rw [row, smul_add, smul_inv_smul₀ (by exact_mod_cast hc.ne' : (c : ℂ) ≠ 0),offset]
    abel
  rw [regularizedDistance, h, quad_real, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq hc.le]

theorem rms_rescale (P : Matrix (Fin n) (Fin n) ℂ) (hc : 0 < c) (η : ℝ)
    (u : EuclideanSpace ℂ (Fin n))
    (hw : c^2 * w = (d : ℝ)/n * (1 - (d : ℝ)/n)) :
    regularizedDistanceScale P (c*η) (offset d c u) (rowBernoulliParameter n d) =
      c * rms P η u w := by
  rw [regularizedDistanceScale, regularizedDistanceScaleSq, offset, sub_add_cancel, quad_real,
      rowBernoulliParameter_coe, ← hw, mul_pow, mul_assoc (c^2), ← mul_add, ← mul_add,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, rms]

def logRow (P : Matrix (Fin n) (Fin n) ℂ) (η c : ℝ) (u : EuclideanSpace ℂ (Fin n))
    (s : RowSlice n d) := Real.log (Real.sqrt (η^2 + matrixEuclideanQuadratic P (row c u s)))

theorem logRow_bound (hd : 0 < d) (hdn : d ≤ n)
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsPositiveMatrixContraction P)
    (hc : 0 < c) (hη : 0 < η) (u : EuclideanSpace ℂ (Fin n))
    (hw : c^2 * w = (d : ℝ)/n * (1 - (d : ℝ)/n)) :
    finiteMean (fun s : RowSlice n d => |logRow P η c u s - Real.log (rms P η u w)|) ≤
      (288 * Real.sqrt (rowLogDegree d) + 6) / (c*η) := by
  have hp : (rowBernoulliParameter n d) ≤ 1 := rowBernoulliParameter_le_one (by omega) hdn
  have hm := (regularizedDistanceMean_ge_eta hP.1 _ hp (c*η) (offset d c u)).trans
    (regularizedDistanceMean_le_scale hP.1 _ hp (c*η) (offset d c u))
  rw [rms_rescale P hc η u hw] at hm
  have hR := lt_of_lt_of_le (mul_pos hc hη) hm
  have hr : 0 < rms P η u w := pos_of_mul_pos_right hR hc.le
  refine le_trans (finiteMean_mono ?_) (log_rms hd hdn hP (mul_pos hc hη) (offset d c u))
  intro s
  have hA := matrixEuclideanQuadratic_nonneg hP.1 (row c u s)
  rw [distance_rescale P hc, rms_rescale P hc η u hw,
    Real.log_mul hc.ne' (by positivity), Real.log_mul hc.ne' hr.ne', add_sub_add_left_eq_sub]
  exact le_rfl

end Dense

end CircularLaw
