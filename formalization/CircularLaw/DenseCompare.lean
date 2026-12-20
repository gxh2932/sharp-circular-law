import CircularLaw.DenseRescale

/-!
# A uniform one-row estimate between two independently sampled slice laws
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

variable {n a d : ℕ} {η : ℝ}

theorem half_fraction (ha : 0 < a) (han : 2*a ≤ n) :
    (a : ℝ)/n ≤ 1/2 := by
  have hn : 0 < n := by omega
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
  linarith [show 2 * (a : ℝ) ≤ n by exact_mod_cast han]

theorem rms_change {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsPositiveMatrixContraction P)
    (hη : 0 < η) (u : EuclideanSpace ℂ (Fin n)) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    |Real.log (rms P η u (1/(n : ℝ))) - Real.log (rms P η u ((1-x)/(n : ℝ)))| ≤ 2*x := by
  let b := η^2 + matrixEuclideanQuadratic P u
  let c := 1 / (n : ℝ) * P.trace.re
  have hb : 0 < b := add_pos_of_pos_of_nonneg (by positivity)
    (matrixEuclideanQuadratic_nonneg hP.1 u)
  have hc : 0 ≤ c := mul_nonneg (by positivity) (positiveContraction_trace_nonneg hP)
  have hx : 0 ≤ 1 - x := by linarith
  let D := Real.sqrt (b+c)
  let Y := Real.sqrt (b+(1-x)*c)
  have hd : 0 < D := by unfold D; positivity
  have hy : 0 < Y := by unfold Y; positivity
  have hd' : D^2 = b+c := Real.sq_sqrt (by positivity)
  have hy' : Y^2 = b+(1-x)*c := Real.sq_sqrt (by positivity)
  have ht : Y ≤ D := by nlinarith [mul_nonneg h0 hc]
  have hl : (1-x)*D ≤ Y := by
    have h2 : (1-x)*D^2 ≤ Y^2 := by rw [hd',hy']; nlinarith
    have h3 := mul_le_mul_of_nonneg_right (show (1-x)^2 ≤ 1-x by nlinarith) (sq_nonneg D)
    nlinarith
  have hl' : D ≤ 2 * Y := by nlinarith
  have he : rms P η u (1/(n : ℝ)) = D := by unfold rms D b c; congr 1; ring
  have he' : rms P η u ((1-x)/(n : ℝ)) = Y := by unfold rms Y b c; congr 1; ring
  rw [he, he']
  refine (abs_log_sub_log_le_distance_div_lower hy ht le_rfl).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr ht), div_le_iff₀ hy]
  nlinarith [mul_le_mul_of_nonneg_left hl' h0]

def bulkRoot (n d : ℕ) := Real.sqrt (bulkScaleSq n d)
def rowCost (n a : ℕ) (η : ℝ) :=
  (288 * Real.sqrt (rowLogDegree n) + 6) / ((Real.sqrt (a : ℝ) / 2)*η)
def compareCost (n d a : ℕ) (η : ℝ) := rowCost d a η + 2*((a : ℝ)/n) + rowCost d a η

theorem root_lower (ha : 0 < a) (had : a ≤ d) (hdn : 2*d ≤ n) :
    Real.sqrt (a : ℝ) / 2 ≤ bulkRoot n d := by
  have hd : 0 < d := by omega
  have h := half_fraction hd hdn
  have hab : (a : ℝ) ≤ d := by exact_mod_cast had
  have hnn := bulkScaleSq_pos hd (by omega : d < n)
  unfold bulkRoot
  have hv := Real.sq_sqrt hnn.le
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), hv, bulkScaleSq]
  nlinarith [Nat.cast_nonneg (α := ℝ) d, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) d)]

theorem cost_bound (ha : 0 < a) (hd : 0 < d) (hdn : d ≤ n) (hη : 0 < η)
    {c : ℝ} (hc : Real.sqrt (a : ℝ) / 2 ≤ c) :
    (288 * Real.sqrt (rowLogDegree d) + 6) / (c*η) ≤ rowCost n a η := by
  have hn : 0 < n := by omega
  have hlog : rowLogDegree d ≤ rowLogDegree n := by
    rw [rowLogDegree_eq _ hd, rowLogDegree_eq _ hn]
    gcongr
  unfold rowCost
  gcongr

theorem compare_row (ha : 0 < a) (had : a ≤ d) (hdn : 2*d ≤ n)
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsPositiveMatrixContraction P)
    (hη : 0 < η) (u : EuclideanSpace ℂ (Fin n)) :
    finiteMean (fun s : RowSlice n d × RowSlice n a =>
      |logRow P η (bulkRoot n d) u s.1 - logRow P η (Real.sqrt a) u s.2|) ≤ compareCost n d a η := by
  have hd : 0 < d := by omega
  have hn : 0 < n := by omega
  letI : Nonempty (RowSlice n d) := rowSlice_nonempty (by omega)
  letI : Nonempty (RowSlice n a) := rowSlice_nonempty (by omega)
  have hr := root_lower ha had hdn
  have hc : 0 < bulkRoot n d := lt_of_lt_of_le (by positivity) hr
  have hq : bulkRoot n d ^ 2 * (1 / (n : ℝ)) = (d : ℝ)/n * (1 - (d : ℝ)/n) := by
    rw [bulkRoot, Real.sq_sqrt (bulkScaleSq_pos hd (by omega : d < n)).le, bulkScaleSq]
    ring
  have hq' : (Real.sqrt a)^2 * ((1-(a : ℝ)/n)/n) = (a : ℝ)/n * (1-(a : ℝ)/n) := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have h1 := (logRow_bound hd (by omega) hP hc hη u hq).trans
    (cost_bound (n := d) ha hd le_rfl hη hr)
  have h2 := (logRow_bound (c := Real.sqrt a) ha (by omega) hP (by positivity) hη u hq').trans
    (cost_bound (n := d) (c := Real.sqrt a) ha ha (by omega) hη (by linarith [Real.sqrt_nonneg (a : ℝ)]))
  let f := fun s : RowSlice n d => logRow P η (bulkRoot n d) u s
  let g := fun s : RowSlice n a => logRow P η (Real.sqrt a) u s
  let D := Real.log (rms P η u (1/n))
  let Y := Real.log (rms P η u ((1-(a : ℝ)/n)/n))
  have hmid : |D-Y| ≤ 2*((a : ℝ)/n) := rms_change hP hη u (by positivity) (half_fraction ha (by omega))
  have hh (s : RowSlice n d × RowSlice n a) :
      |f s.1 - g s.2| ≤ |f s.1 - D| + 2*((a : ℝ)/n) + |g s.2 - Y| := by
    rw [abs_sub_comm (g s.2) Y]
    exact (abs_sub_le _ Y _).trans (add_le_add ((abs_sub_le _ D _).trans
      (add_le_add le_rfl hmid)) le_rfl)
  refine (finiteMean_mono hh).trans ?_
  rw [finiteMean_add, finiteMean_add, finiteMean_const,
      finiteMean_fst (fun s => |f s-D|), finiteMean_snd (fun s => |g s-Y|)]
  exact add_le_add (add_le_add h1 le_rfl) h2

end Dense

end CircularLaw
