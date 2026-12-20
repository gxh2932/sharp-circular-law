import CircularLaw.RowSliceSupportContainment

/-!
# Expansion with the retained logarithmic ratio

The exponent keeps `(d*k-u)*log(n/u)` instead of replacing it by an
order-`d*k` Chernoff cost. A fixed small upper rank then permits constant
degree conditions, rather than a degree bound proportional to `log n`.
-/

noncomputable section
set_option maxHeartbeats 1000000
open Classical
open scoped BigOperators

namespace CircularLaw

theorem row_slice_small_out_neighbour_entropy {n d k u : ℕ}
    (hn : 0 < n) (hdn : d ≤ n) (hk : 0 < k) (hkn : k ≤ n) (hu : 0 < u) (hun : u ≤ n) :
    uniformProbability (fun rows : RowSliceMatrix n d =>
      ∃ S : Finset (Fin n), S.card = k ∧ (rowSliceOutNeighbours S rows).card ≤ u) ≤
      Real.exp ((k : ℝ) * (1 + Real.log ((n : ℝ) / k)) + u -
        ((d : ℝ) * k - u) * Real.log ((n : ℝ) / u)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hPower : ((u : ℝ) / n) ^ (d * k) =
      Real.exp ((d : ℝ) * k * Real.log ((u : ℝ) / n)) := by
    rw [show (d : ℝ) * k = ((d * k : ℕ) : ℝ) by push_cast; rfl,
      Real.exp_nat_mul, Real.exp_log (div_pos huR hnR)]
  apply (row_slice_small_out_neighbour_counting hn hdn hun).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul (choose_le_exp_entropy hn hk hkn) (choose_le_exp_entropy hn hu hun)
      (Nat.cast_nonneg _) (Real.exp_nonneg _)) (by positivity)).trans_eq
  rw [hPower, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Real.log_div (mul_pos (Real.exp_pos 1) hnR).ne' hkR.ne',
    Real.log_div (mul_pos (Real.exp_pos 1) hnR).ne' huR.ne',
    Real.log_mul (Real.exp_pos 1).ne' hnR.ne', Real.log_exp,
    Real.log_div hnR.ne' hkR.ne', Real.log_div hnR.ne' huR.ne', Real.log_div huR.ne' hnR.ne']
  ring

theorem small_out_neighbour_entropy_gain {n d k u : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hk : 0 < k) (hu : 0 < u)
    {ε : ℝ} (hε : 0 < ε) (hDegree : 2 ≤ ε * d)
    (hSize : (u : ℝ) ≤ (1 - ε) * d * k)
    (hScale : 8 / ε ≤ Real.log ((n : ℝ) / ((d : ℝ) * k))) :
    (k : ℝ) * (1 + Real.log ((n : ℝ) / k)) + u -
      ((d : ℝ) * k - u) * Real.log ((n : ℝ) / u) ≤
      -(ε / 4) * d * k * Real.log ((n : ℝ) / ((d : ℝ) * k)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  let D := (d : ℝ) * k
  let x := Real.log ((n : ℝ) / D)
  let y := Real.log ((n : ℝ) / u)
  have hD : 0 < D := mul_pos hdR hkR
  have huD : (u : ℝ) ≤ D := by
    have hNonneg : 0 ≤ ε * D := mul_nonneg hε.le hD.le
    change (u : ℝ) ≤ (1 - ε) * d * k at hSize
    dsimp [D] at hNonneg ⊢
    nlinarith only [hSize, hNonneg]
  have hxy : x ≤ y := Real.log_le_log (div_pos hnR hD)
    (div_le_div_of_nonneg_left hnR.le huR huD)
  have hx : 0 ≤ x := (div_pos (by norm_num : (0 : ℝ) < 8) hε).le.trans hScale
  have hy : 0 ≤ y := hx.trans hxy
  have hLogK : Real.log ((n : ℝ) / k) = Real.log d + x := by
    dsimp [x, D]
    rw [Real.log_div hnR.ne' hkR.ne', Real.log_div hnR.ne' (mul_pos hdR hkR).ne',
      Real.log_mul hdR.ne' hkR.ne']
    ring
  have hLogD : 1 + Real.log (d : ℝ) ≤ d := by linarith [Real.log_le_sub_one_of_pos hdR]
  have hLogScaled := mul_le_mul_of_nonneg_left hLogD hkR.le
  have hDegreeScaled := mul_le_mul_of_nonneg_right hDegree hkR.le
  have hGap : ε / 2 * D ≤ D - u - k := by
    dsimp [D]
    nlinarith only [hSize, hDegreeScaled]
  have hGapY := mul_le_mul_of_nonneg_right hGap hy
  have hScaleY : 8 / ε ≤ y := hScale.trans hxy
  have hScaleMul := (div_le_iff₀ hε).mp hScaleY
  have hAbsorb : 2 * D ≤ ε / 4 * D * y := by
    have h := mul_le_mul_of_nonneg_right hScaleMul hD.le
    nlinarith only [h]
  have hShiftLog := mul_le_mul_of_nonneg_left hxy hkR.le
  rw [hLogK]
  calc
    _ = (k : ℝ) * (1 + Real.log d + x) + u - (D - u) * y := by dsimp [D, y]; ring
    _ ≤ 2 * D - (D - u - k) * y := by
      dsimp [D] at hLogScaled ⊢
      nlinarith only [hLogScaled, hShiftLog, huD]
    _ ≤ 2 * D - ε / 2 * D * y := by linarith only [hGapY]
    _ ≤ -(ε / 4) * D * y := by linarith only [hAbsorb]
    _ ≤ -(ε / 4) * D * x := mul_le_mul_of_nonpos_left hxy
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hε.le (by norm_num))) hD.le)
    _ = _ := by dsimp [D, x]; ring

theorem row_slice_out_expansion_failure_sharp {n d k : ℕ}
    (hn : 0 < n) (hd : 32 ≤ d) (hdn : d ≤ n) (hk : 0 < k) (hkn : k ≤ n)
    (hScale : 128 ≤ Real.log ((n : ℝ) / ((d : ℝ) * k))) :
    uniformProbability (fun rows : RowSliceMatrix n d => ¬RowSliceOutExpansion k (1 / 16) rows) ≤
      Real.exp (-(1 / 64 : ℝ) * d * k * Real.log ((n : ℝ) / ((d : ℝ) * k))) := by
  let u : ℕ := ⌊(15 / 16 : ℝ) * d * k⌋₊
  have hdR : (32 : ℝ) ≤ d := by exact_mod_cast hd
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hProduct : (32 : ℝ) ≤ (d : ℝ) * k := by nlinarith
  have hUPos : 0 < u := Nat.floor_pos.mpr (by nlinarith only [hProduct])
  have hUSize : (u : ℝ) ≤ (1 - (1 / 16 : ℝ)) * d * k := by
    have h := Nat.floor_le (by positivity : (0 : ℝ) ≤ (15 / 16 : ℝ) * d * k)
    convert h using 1
    norm_num
  have hDPos : 0 < (d : ℝ) * k := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hRatio : 1 ≤ (n : ℝ) / ((d : ℝ) * k) := by
    have h := Real.exp_le_exp.mpr (show (0 : ℝ) ≤ Real.log ((n : ℝ) / ((d : ℝ) * k)) by linarith)
    simpa only [Real.exp_zero, Real.exp_log (div_pos hnR hDPos)] using h
  have hDK : (d : ℝ) * k ≤ n := (one_le_div hDPos).mp hRatio
  have hUN : u ≤ n := by
    have h : (u : ℝ) ≤ n := by nlinarith only [hUSize, hDK, hDPos]
    exact_mod_cast h
  have hCover : ∀ rows : RowSliceMatrix n d, ¬RowSliceOutExpansion k (1 / 16) rows →
      ∃ S : Finset (Fin n), S.card = k ∧ (rowSliceOutNeighbours S rows).card ≤ u := by
    intro rows hBad
    unfold RowSliceOutExpansion at hBad
    push_neg at hBad
    obtain ⟨S, hS, hSmall⟩ := hBad
    refine ⟨S, hS, Nat.le_floor ?_⟩
    convert hSmall.le using 1
    norm_num
  apply (uniformProbability_mono hCover).trans ((row_slice_small_out_neighbour_entropy hn hdn hk hkn hUPos hUN).trans ?_)
  apply Real.exp_le_exp.mpr
  have h := small_out_neighbour_entropy_gain hn (by omega) hk hUPos
    (by norm_num : (0 : ℝ) < 1 / 16) (by linarith only [hdR] : 2 ≤ (1 / 16 : ℝ) * d) hUSize
    (by norm_num; exact hScale : 8 / (1 / 16 : ℝ) ≤ Real.log ((n : ℝ) / ((d : ℝ) * k)))
  convert h using 1
  norm_num

end CircularLaw
