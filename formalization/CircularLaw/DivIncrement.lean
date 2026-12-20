import CircularLaw.DivProbe

/-!
# A bounded cost for each successful increase in rank
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

variable {n m r u : ℕ} {γ η L : ℝ}

def charge (γ L : ℝ) := 1 + Real.log L - Real.log γ

theorem charge_one (hγ : 0 < γ) (hle : γ ≤ L) : 1 ≤ charge γ L := by
  unfold charge
  linarith only [Real.log_le_log hγ hle]

theorem deficit_insert {B : Matrix (Fin (n+1)) (Fin m) ℂ}
    (hr : r ≤ n) (hη : 0 < η) (hγ : 0 < γ) (hle : γ ≤ L)
    (hNorm : η + ‖lastRowVector B‖ ≤ L)
    (ha : Active (B.submatrix Fin.castSucc id) r)
    (hPr : γ * leadingRowSingularProduct (B.submatrix Fin.castSucc id) hr ≤
      leadingRowSingularProduct B (Nat.succ_le_succ hr)) :
    Active B (r+1) ∧
      deficit B (r+1) η ≤ deficit (B.submatrix Fin.castSucc id) r η + charge γ L := by
  have h0 := (active_iff _ hr).mp ha
  have h1 := (mul_pos hγ h0).trans_le hPr
  refine ⟨(active_iff _ _).mpr h1, ?_⟩
  by_cases h : η ≤ sv B r
  · rw [deficit_succ]
    apply add_le_add (deficit_row hr ha)
    have hδ := (delta_upper hη (hη.trans_le h)).trans (div_le_one (hη.trans_le h) |>.mpr h)
    exact hδ.trans (charge_one hγ hle)
  have hp := Real.log_le_log (mul_pos hγ h0) hPr
  rw [Real.log_mul hγ.ne' h0.ne'] at hp
  have hn := Real.log_le_log (show 0 < η + ‖lastRowVector B‖ by positivity) hNorm
  rw [deficit_eq B (Nat.succ_le_succ hr), deficit_eq _ hr,
    leading_row_log_prefix_eq_neg_log_product _ _ h0.ne',
    leading_row_log_prefix_eq_neg_log_product _ _ h1.ne', charge]
  linarith only [hp, hn, softPrefix_insert B hr hη (le_of_not_ge h)]

def rowMiss (B : Matrix (Fin (n+1)) (Fin m) ℂ) (u : ℕ) (γ η L : ℝ) :=
  L < η + ‖lastRowVector B‖ ∨
    probeFailure (B.submatrix Fin.castSucc id) u γ (rowAdjointVector (lastRowVector B))

def colMiss (B : Matrix (Fin n) (Fin (m+1)) ℂ) (u : ℕ) (γ η L : ℝ) :=
  L < η + ‖lastColumnVector B‖ ∨
    probeFailure (B.submatrix id Fin.castSucc)ᴴ u γ (lastColumnVector B)

theorem colMiss_iff (B : Matrix (Fin n) (Fin (m+1)) ℂ) :
    colMiss B u γ η L ↔ rowMiss Bᴴ u γ η L := by
  have he : lastRowVector Bᴴ = rowAdjointVector (lastColumnVector B) := by
    ext i
    rw [row_adjoint_vector_apply]
    rfl
  have hn : ‖lastRowVector Bᴴ‖ = ‖lastColumnVector B‖ := by
    rw [he, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [row_adjoint_vector_apply]
  rw [colMiss, rowMiss, hn, he, row_adjoint_vector_involutive]
  rfl

theorem row_increment {B : Matrix (Fin (n+1)) (Fin m) ℂ}
    (hu : 0 < u) (hr : r+u ≤ n) (hη : 0 < η) (hγ : 0 < γ) (hle : γ ≤ L)
    (ha : Active (B.submatrix Fin.castSucc id) r)
    (h : ¬rowMiss B u γ η L) :
    Active B (r+1) ∧
      deficit B (r+1) η ≤ deficit (B.submatrix Fin.castSucc id) r η + charge γ L := by
  exact deficit_insert (by omega) hη hγ hle (le_of_not_gt fun hN => h (.inl hN)) ha
    (probe_product hu hr fun hP => h (.inr hP))

theorem col_increment {B : Matrix (Fin n) (Fin (m+1)) ℂ}
    (hu : 0 < u) (hr : r+u ≤ m) (hr' : r+1 ≤ n)
    (hη : 0 < η) (hγ : 0 < γ) (hle : γ ≤ L)
    (ha : Active (B.submatrix id Fin.castSucc) r)
    (h : ¬colMiss B u γ η L) :
    Active B (r+1) ∧
      deficit B (r+1) η ≤ deficit (B.submatrix id Fin.castSucc) r η + charge γ L := by
  have h0 : r ≤ n := by omega
  have h1 : r ≤ m := by omega
  have h2 := row_increment (B := Bᴴ) hu hr hη hγ hle (ha.adj h0 h1) ((colMiss_iff B).not.mp h)
  rw [deficit_adj B hr' (Nat.succ_le_succ h1), deficit_adj _ h0 h1, active_iff _ hr',
    leading_row_singular_product_conjTranspose _ _ (Nat.succ_le_succ h1), ← active_iff]
  exact h2

end Divergent

end CircularLaw
