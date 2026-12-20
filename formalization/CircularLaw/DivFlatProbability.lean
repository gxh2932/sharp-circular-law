import CircularLaw.DivTentTest

/-!
# A quantitative obstruction when either degree stays bounded
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped ENNReal
variable {n d D : ℕ}

def atomRadius (D : ℕ) : ℝ := Real.exp (-2*(D:ℝ)) / 8

theorem atomRadius_pos (D : ℕ) : 0 < atomRadius D := by unfold atomRadius; positivity

theorem atomRadius_le (D : ℕ) : atomRadius D ≤ 1 := by
  unfold atomRadius
  have he := Real.exp_le_one_iff.mpr (show -2*(D:ℝ) ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) D])
  linarith

theorem void_lower (hn : 0 < n) (h : 2*D ≤ n) :
    8 * atomRadius D ≤ (1-(D:ℝ)/n)^n := by
  let x := (D:ℝ)/n
  have hx : x ≤ 1/2 := by
    unfold x
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul,mul_comm]
    exact_mod_cast h
  have hx0 : 0 ≤ x := by unfold x; positivity
  have he : Real.exp (-(2*x)) ≤ 1-x := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
    have hh := Real.add_one_le_exp (2*x)
    nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 1-x by linarith),
      mul_le_mul_of_nonneg_right hx hx0]
  have hu := pow_le_pow_left₀ (Real.exp_pos _).le he n
  rw [← Real.exp_nat_mul, show (n:ℝ) * -(2*x) = -2*(D:ℝ) by unfold x; field_simp] at hu
  unfold atomRadius
  exact (by ring : 8 * (Real.exp (-2*(D:ℝ)) / 8) = Real.exp (-2*(D:ℝ))).le.trans hu

def flat (c : ℂ) (x : RowSliceMatrix n d) :=
  Finset.univ.filter (fun j => ∀ i, rowEntry (x i) j = c)

theorem flat_column (j : Fin n) (c : ℂ) :
    uniformProbability (fun x : RowSliceMatrix n d => j ∈ flat c x) =
      uniformProbability (fun y : RowSlice n d => rowEntry y j = c) ^ n := by
  simp only [flat,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [uniformProbability_pi (fun _ : Fin n => fun y : RowSlice n d => rowEntry y j = c)]
  simp

theorem flat_chance (hd : d ≤ n) (hn : 0 < n) (hD : 2*D ≤ n) (h : min d (n-d) ≤ D) :
    ∃ c : ℂ, ∀ j : Fin n, 8 * atomRadius D ≤
      uniformProbability (fun x : RowSliceMatrix n d => j ∈ flat c x) := by
  letI := rowSlice_nonempty hd
  have hd' : (D:ℝ) ≤ n := by exact_mod_cast (show D ≤ n by omega)
  have hpos : 0 ≤ 1-(D:ℝ)/n := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hd')
  by_cases hl : d ≤ D
  · refine ⟨0,fun j => ?_⟩
    rw [flat_column]
    have he (y : RowSlice n d) : rowEntry y j = 0 ↔ j ∉ y.val := by
      by_cases hh : j ∈ y.val <;> simp [rowEntry,hh]
    simp only [he, uniformProbability_not,coordinate_probability hd]
    exact (void_lower hn hD).trans (pow_le_pow_left₀ hpos (by gcongr) n)
  refine ⟨1,fun j => ?_⟩
  rw [flat_column]
  have he (y : RowSlice n d) : rowEntry y j = 1 ↔ j ∈ y.val := by
    by_cases hh : j ∈ y.val <;> simp [rowEntry,hh]
  simp only [he,coordinate_probability hd]
  refine (void_lower hn hD).trans (pow_le_pow_left₀ hpos ?_ n)
  rw [sub_le_iff_le_add, ← add_div,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show n ≤ d+D by omega)

end Divergent

end CircularLaw
