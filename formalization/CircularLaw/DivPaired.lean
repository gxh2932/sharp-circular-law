import CircularLaw.DivIncrement

/-!
# Gaining two ranks in a row and column pair
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

variable {s r u : ℕ} {γ η L : ℝ}

theorem keep_pair (B : Matrix (Fin (s+1)) (Fin (s+1)) ℂ) (hr : r ≤ s)
    (ha : Active (B.submatrix Fin.castSucc Fin.castSucc) r) :
    Active B r ∧ deficit B r η ≤ deficit (B.submatrix Fin.castSucc Fin.castSucc) r η := by
  let M := B.submatrix Fin.castSucc id
  have ha' := ha.adj hr hr
  have hr' : r ≤ s+1 := hr.trans (Nat.le_succ _)
  have hm := Active.row (B := Mᴴ) hr ha'
  have hm' := hm.adj hr' hr
  rw [Matrix.conjTranspose_conjTranspose] at hm'
  refine ⟨Active.row (B := B) hr hm', (deficit_row hr hm').trans ?_⟩
  change deficit M r η ≤ _
  rw [deficit_adj M hr hr', deficit_adj _ hr hr]
  exact deficit_row hr ha'

def pairMiss (B : Matrix (Fin (s+1)) (Fin (s+1)) ℂ) (u : ℕ) (γ η L : ℝ) :=
  colMiss (B.submatrix Fin.castSucc id) u γ η L ∨ rowMiss B u γ η L

theorem pair_increment (B : Matrix (Fin (s+1)) (Fin (s+1)) ℂ)
    (hu : 0 < u) (hr : r ≤ s) (hη : 0 < η) (hγ : 0 < γ) (hle : γ ≤ L)
    (ha : Active (B.submatrix Fin.castSucc Fin.castSucc) r) :
    ∃ r' ≤ s+1, Active B r' ∧
      deficit B r' η ≤ deficit (B.submatrix Fin.castSucc Fin.castSucc) r η + 2 * charge γ L ∧
      min (s+1-u) (r+2) ≤ r' + (if pairMiss B u γ η L then 2 else 0) := by
  have hc := charge_one hγ hle
  obtain ⟨ha',hD⟩ := keep_pair (η := η) B hr ha
  by_cases h : pairMiss B u γ η L
  · rw [if_pos h]
    exact ⟨r,by omega,ha',by linarith,by omega⟩
  rw [if_neg h]
  by_cases he : r+u ≤ s
  · let M := B.submatrix Fin.castSucc id
    have h1 : r+1 ≤ s := by omega
    obtain ⟨hm,hm'⟩ := col_increment (B := M) hu he h1 hη hγ hle ha (fun hc' => h (.inl hc'))
    change deficit M (r+1) η ≤ deficit (B.submatrix Fin.castSucc Fin.castSucc) r η + charge γ L at hm'
    by_cases hh : r+1+u ≤ s
    · obtain ⟨hb,hb'⟩ := row_increment (B := B) hu hh hη hγ hle hm (fun hr' => h (.inr hr'))
      refine ⟨r+2, by omega,hb, ?_, by omega⟩
      change deficit B (r+2) η ≤ deficit M (r+1) η + charge γ L at hb'
      linarith
    · refine ⟨r+1,by omega,Active.row (B := B) h1 hm, ?_, by omega⟩
      exact (deficit_row (B := B) h1 hm).trans (by change deficit M (r+1) η ≤ _; linarith)
  · exact ⟨r,by omega,ha',by linarith,by omega⟩

end Divergent

end CircularLaw
