import CircularLaw.DivFreshNorm
import CircularLaw.RowLoadFailure

/-!
# The unconditional fresh-row estimate at an arbitrary prefix
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix InnerProductSpace

theorem prob_split {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} {p q : ℝ}
    (hf : uniformProbability F ≤ p) (he : uniformProbability (fun x => ¬F x ∧ E x) ≤ q) :
    uniformProbability E ≤ p + q := by
  refine (uniformProbability_mono ?_).trans ((uniformProbability_or_le F
    (fun x => ¬F x ∧ E x)).trans (add_le_add hf he))
  intro x hx
  by_cases h : F x
  · exact .inl h
  exact .inr ⟨h,hx⟩

theorem prob_restrict {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] [Fintype α] [Nonempty α]
    (u : ι ↪ κ) {E : (ι → α) → Prop} {p : ℝ} (h : uniformProbability E ≤ p) :
    uniformProbability (fun x : κ → α => E (fun i => x (u i))) ≤ p := by
  simpa only [uniformProbability] using
    (uniformProbability_pi_embedding_restrict u E).le.trans h

variable {n N s d k : ℕ} {z : ℂ}

theorem cast_rows (f : Fin (s+1) ↪ Fin N) (x : Fin (s+1) → RowSlice N d) (z : ℂ) :
    (sample f z x).submatrix Fin.castSucc id =
      diagonalEmbeddedShift (Divergent.visible f (fun i : Fin s => x i.castSucc)) Fin.castSuccEmb z := by
  ext i j
  simp [sample_apply, diagonalEmbeddedShift, visible]

theorem Stage.fresh_row (h : Stage n N s d k z) (f : Fin (s+1) ↪ Fin N)
    (hp : 2 * (sliceSmallBallDegreeConstant beta / Real.sqrt d) ≤ tiny) :
    uniformProbability (fun x : Fin (s+1) → RowSlice N d =>
      rowMiss (sample f z x) (reserve k) (gate n k) (floorRidge n d k) (cap d)) ≤ tiny + tiny := by
  letI := rowSlice_nonempty (show d ≤ N by have := h.degree_visible; omega)
  apply prob_split (prob_restrict Fin.castSuccEmb (h.spread_right f))
  apply probability_resample_bound (Fin.last s)
  intro x
  let A := (sample f z x).submatrix Fin.castSucc id
  by_cases hw : stepWide A Set.univ n N k
  · refine (uniformProbability_mono ?_).trans (h.fresh_probe f
      (EuclideanSpace.single (Fin.last s) (-z)) A hw hp)
    intro y hy
    have hg := hy.2.resolve_left (h.row_cap f _).not_gt
    rw [last_row, Function.update_self, cast_rows] at hg
    unfold A
    rw [cast_rows]
    simpa only [Function.update_of_ne (Fin.castSucc_ne_last _), fresh] using hg
  · have he : ∀ y : RowSlice N d, ¬(¬¬stepWide
        (diagonalEmbeddedShift (Divergent.visible f (fun i : Fin s =>
          Function.update x (Fin.last s) y i.castSucc)) Fin.castSuccEmb z) Set.univ n N k) := by
      intro y
      simpa only [A, cast_rows, not_not, Function.update_of_ne (Fin.castSucc_ne_last _)] using hw
    refine le_trans (uniformProbability_mono (F := fun _ => False) ?_) ?_
    · exact fun y hy => he y hy.1
    simpa [uniformProbability] using tiny_pos.le

end Divergent

end CircularLaw
