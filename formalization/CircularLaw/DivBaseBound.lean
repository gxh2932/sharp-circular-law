import CircularLaw.DivSurvivors
import CircularLaw.DivCountRisk

/-!
# A finite starting estimate for every visible square prefix
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {n M N d r m k : ℕ}

def Fail (f : Fin M ↪ Fin N) (d k : ℕ) (z : ℂ) (t : ℝ) :=
  uniformProbability (fun x : Fin M → RowSlice N d => ¬Above (sample f z x) k t)

theorem base_bound (hd : 0 < d) (hdN : d ≤ N) (hMN : M ≤ n)
    (hk : k ≤ M) (hr : 0 < r) (hr' : 3*r ≤ k/2)
    (hR : 1 ≤ baseRadius d) (hQ : 256 * baseRadius d ^ 2 ≤ rowLogComparisonQ N d r)
    (hS : (bulk d)^2 * n ≤ baseRadius d ^ 2 * r)
    (hE : (n : ℝ) * baseError d ≤ 1/2 * r)
    (f : Fin M ↪ Fin N) (z : ℂ) :
    Fail f d k z (bulk d) ≤ rankError n k := by
  letI := rowSlice_nonempty hdN
  have hM : 0 < M := by omega
  refine (amplify hM (sample (d := d) f z) (sample_local f z) ?_).trans
    (rankError_mono hM hMN le_rfl)
  let m := M-r-1
  have hm : m+1+r = M := by unfold m; omega
  let g : Fin (m+1) ↪ Fin M := Fin.castLEEmb (by omega)
  let E := fun i (x : Fin M → RowSlice N d) =>
    finiteRowDistance (complexConjugateRows (matrixRowRestriction (sample f z x) g)) i <
      baseRadius d
  refine count_risk Finset.univ E _ hr
    (fun i _ => base_distance hd hdN hR hQ f z g (by omega) i) ?_ ?_
  · intro x hx
    have hn : r < (nearRows (matrixRowRestriction (sample f z x) g) (baseRadius d)).card :=
      lt_of_not_ge (fun hb => hx (above_of_few _ g hr' hm.ge hMN (baseRadius_pos hd)
        (bulk_pos hd) hS hb))
    simpa only [E, Finset.sum_boole, nearRows] using hn.le
  · rw [Finset.card_univ, Fintype.card_fin]
    exact le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show m+1 ≤ n by omega)) (baseError_nonneg d)) hE

theorem ridge_eighth (d : ℕ) : ridge d ^ 8 = d := by
  rw [ridge, Real.rpow_eq_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg d)]
  norm_num

theorem bulkRank_lower {n d k : ℕ} (hd : 0 < d) (hk : bulkRank n d ≤ k) :
    (n : ℝ) ≤ k * ridge d := by
  exact (div_le_iff₀ (ridge_pos hd)).mp (Nat.ceil_le.mp hk)

theorem base_bounds (hd : 0 < d) (hdN : 2*d ≤ N) (hN : N ≤ n)
    (hR : 10000 ≤ ridge d) (hk : bulkRank n d ≤ k) (hr : k ≤ 16*r) :
    1 ≤ baseRadius d ∧
    256 * baseRadius d ^ 2 ≤ rowLogComparisonQ N d r ∧
    (bulk d)^2 * n ≤ baseRadius d ^ 2 * r := by
  have hR1 := (by norm_num : (1 : ℝ) ≤ 10000).trans hR
  have hR0 := ridge_pos hd
  have h1 := (bulkRank_lower hd hk).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr hr) hR0.le)
  push_cast at h1
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp : (d : ℝ) / N ≤ 1/2 := by
    rw [div_le_div_iff₀ hN0 (by norm_num)]
    linarith only [(show (2 : ℝ) * d ≤ N by exact_mod_cast hdN)]
  refine ⟨one_le_pow₀ hR1, ?_, ?_⟩
  · unfold rowLogComparisonQ
    simp only [rowBernoulliParameter_coe]
    refine le_trans (b := (d : ℝ) / N * (1/2) * r) ?_
      (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (by linarith) (by positivity) (mul_nonneg (by positivity) (by linarith)))
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hN0, baseRadius]
    have hh := (Nat.cast_le (α := ℝ) |>.mpr hN).trans h1
    have hu := mul_le_mul_of_nonneg_left hh (show 0 ≤ 256 * (ridge d ^ 3)^2 by positivity)
    rw [← ridge_eighth d] at *
    nlinarith only [hu, mul_le_mul_of_nonneg_right hR
      (show 0 ≤ (ridge d)^7 * (r : ℝ) by positivity), show 0 ≤ (ridge d)^7 * (r : ℝ) by positivity]
  · unfold bulk baseRadius
    have hv : 16 ≤ ridge d := by linarith
    linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ ridge d ^4 by positivity),
      mul_le_mul_of_nonneg_right hv (show 0 ≤ ridge d ^ 5 * (r : ℝ) by positivity)]

end Divergent

end CircularLaw
