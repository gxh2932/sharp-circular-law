import CircularLaw.DivVolume
import CircularLaw.DivLeftExpansion
import CircularLaw.GraphSubspaceSmallBall

/-!
# A common growth estimate for both matrix orientations
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

theorem visible_entry_norm {M N B d : ℕ} (a : Fin B ↪ Fin N)
    (rows : Fin M → RowSlice N d) (i : Fin M) (j : Fin B) :
    ‖visible a rows i j‖ ≤ 1 := by
  by_cases h : a j ∈ (rows i).val <;> simp [visible, rowEntry, h]

theorem visible_adjoint_column_budget {M N B d : ℕ} (a : Fin B ↪ Fin N)
    (rows : Fin M → RowSlice N d) (hMN : M ≤ N) :
    MatrixColumnDegreeBudget (visible a rows)ᴴ 8 N d := by
  intro T
  have hcard (i : Fin M) : (matrixColumnSupport (visible a rows)ᴴ i).card ≤ d := by
    have hh : (matrixColumnSupport (visible a rows)ᴴ i).card =
        ((matrixColumnSupport (visible a rows)ᴴ i).map a).card := by rw [Finset.card_map]
    refine hh.le.trans (le_trans ?_ (rows i).property.le)
    apply Finset.card_le_card
    intro j hj
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hj
    by_contra h
    have hne := (Finset.mem_filter.mp hl).2
    simp [visible, rowEntry, h] at hne
  by_cases hT : T.card = 0
  · simp [Finset.card_eq_zero.mp hT]
  have hsize : T.card ≤ N := by
    exact (Finset.card_le_univ T).trans (by simpa using hMN)
  have hlog : 0 ≤ Real.log ((N : ℝ) / T.card) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast hsize))
  calc
    _ ≤ ∑ _i ∈ T, (d : ℝ) := Finset.sum_le_sum (fun i _ => Nat.cast_le.mpr (hcard i))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      nlinarith [Nat.cast_nonneg (α := ℝ) T.card, Nat.cast_nonneg (α := ℝ) d]

/-- Radius after iterating the graph estimate, relative to the seed amplitude. -/
def growthFactor (N d k : ℕ) : ℝ :=
  sourceGraphIterationRadius (graphGrowthConstant (8 + 1)) 1 N d k 1

theorem growthFactor_pos {N d k : ℕ} (hN : 0 < N) (hd : 0 < d) (hk : 0 < k) :
    0 < growthFactor N d k := by
  unfold growthFactor sourceGraphIterationRadius
  positivity

theorem grow {M B N d k m : ℕ} (P : Matrix (Fin M) (Fin B) ℂ) (e : Fin M ↪ Fin B)
    (z : ℂ) (v : EuclideanSpace ℂ (Fin B)) {a : ℝ}
    (hN : 0 < N) (hBN : B ≤ N) (hd : 32 ≤ d) (hk : 0 < k)
    (hm : 0 < m) (hlog : 1 ≤ Real.log ((N : ℝ) / m)) (hB : 2 * m ≤ B)
    (hz : 1 ≤ ‖z‖) (hz' : ‖z‖ ≤ d) (hP : ∀ i j, ‖P i j‖ ≤ 1)
    (hCol : MatrixColumnDegreeBudget P 8 N d)
    (hUni : MatrixUniqueExpansionBudget P e 1 N d k m)
    (ha : 0 < a) (hseed : k ≤ (coordinateSpreadSet v a).card)
    (hres : ‖(diagonalEmbeddedShift P e z).toEuclideanLin v‖ ^ 2 <
      sourceGraphExpansion N d k * (a * growthFactor N d k) ^ 2 / 8) :
    m ≤ (coordinateSpreadSet v (a * growthFactor N d k)).card := by
  have hdR : (32 : ℝ) ≤ d := by exact_mod_cast hd
  have hn : 0 < (N : ℝ) := by positivity
  have hb : (Fintype.card (Fin B) : ℝ) ≤ N := by rw [Fintype.card_fin]; exact_mod_cast hBN
  have hheavy := matrix_heavy_row_budget_of_column_degree P (by norm_num : (0 : ℝ) ≤ 8)
    hn (by linarith : (1 : ℝ) ≤ d) (by linarith) hb hP (by norm_num : (0 : ℝ) < 1) le_rfl hCol
  by_cases hkm : k ≤ m
  · have hEq : sourceGraphIterationRadius (graphGrowthConstant (8 + 1)) 1 N d k a =
        a * growthFactor N d k := by simp [growthFactor, sourceGraphIterationRadius]
    have h := source_graph_near_kernel_iterated_spread P e z v (by norm_num : (0 : ℝ) ≤ 8)
      (by norm_num : (0 : ℝ) < 1) le_rfl hn (by linarith : (4 : ℝ) ≤ d)
      hk (by exact_mod_cast hkm : (k : ℝ) ≤ m) (by positivity)
      (by exact_mod_cast (show m ≤ N by omega)) hlog (by exact_mod_cast hB)
      hz hz' hCol hUni hheavy ha
      (ordered_norm_at_ge_of_coordinate_spread v hk (by omega) hseed)
      (by simpa only [one_pow, mul_one, hEq] using hres)
    rw [hEq] at h
    exact_mod_cast h.le
  · have hkB : k ≤ B := hseed.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
    have hle : growthFactor N d k ≤ 1 := by
      unfold growthFactor sourceGraphIterationRadius
      rw [one_mul, one_mul]
      have hh : (k : ℝ) ≤ (d : ℝ) * N := by
        have hkn : (k : ℝ) ≤ N := by exact_mod_cast hkB.trans hBN
        nlinarith
      exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity)
        ((div_le_one (by positivity)).mpr hh))
    refine (le_trans (le_of_not_ge hkm) hseed).trans (Finset.card_le_card ?_)
    intro i hi
    simp only [coordinateSpreadSet, Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, (mul_le_of_le_one_right ha.le hle).trans hi.2⟩

end Divergent

end CircularLaw
