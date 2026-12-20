import CircularLaw.DivPaired

/-!
# An insertion argument with a deterministic allowance for failed tests
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

abbrev block (Z : ℕ → ℕ → ℂ) (s t : ℕ) : Matrix (Fin s) (Fin t) ℂ :=
  fun i j => Z i j

abbrev corner (Z : ℕ → ℕ → ℂ) (s : ℕ) := block Z s s

def badPairs (Z : ℕ → ℕ → ℂ) (a b u : ℕ) (γ η L : ℝ) :=
  ∑ i ∈ Finset.range b, if pairMiss (corner Z (a+i+1)) u γ η L then 1 else 0

def Above {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) (k : ℕ) (t : ℝ) :=
  ∀ i < n-k, t ≤ sv A i

variable {a b u r : ℕ} {γ η L : ℝ}

theorem trajectory (Z : ℕ → ℕ → ℂ) (b : ℕ)
    (hu : 0 < u) (hr : r ≤ a) (hη : 0 < η) (hγ : 0 < γ) (hle : γ ≤ L)
    (ha : Active (corner Z a) r) :
    ∃ r' ≤ a+b, Active (corner Z (a+b)) r' ∧
      deficit (corner Z (a+b)) r' η ≤ deficit (corner Z a) r η + 2 * b * charge γ L ∧
      min (a+b-u) (r+2*b) ≤ r' + 2 * badPairs Z a b u γ η L := by
  induction b with
  | zero =>
    exact ⟨r, hr, ha, by simp, by simp [badPairs]⟩
  | succ b ih =>
    obtain ⟨j,hj,hActive,hDef,hRank⟩ := ih
    obtain ⟨j',hj',hActive',hDef',hRank'⟩ :=
      pair_increment (corner Z (a+b+1)) hu hj hη hγ hle hActive
    refine ⟨j',hj',hActive', ?_, ?_⟩
    · change deficit (corner Z (a+b+1)) j' η ≤ deficit (corner Z (a+b)) j η + 2 * charge γ L at hDef'
      rw [Nat.cast_succ, ← Nat.add_assoc]
      linarith only [hDef, hDef']
    · have he : badPairs Z a (b+1) u γ η L = badPairs Z a b u γ η L +
          (if pairMiss (corner Z (a+b+1)) u γ η L then 1 else 0) :=
        Finset.sum_range_succ _ _
      rw [he]
      split_ifs at hRank' ⊢ <;> omega

theorem deficit_result {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {k : ℕ} (hη : 0 < η) (ha : Active A r) {t C : ℝ}
    (hlog : Real.log t ≤ Real.log η) (hD : deficit A r η ≤ C)
    (hr : n-k < r)
    (hGap : C ≤ ((r : ℝ) - (n-k : ℕ)) * (Real.log η - Real.log t)) :
    Above A k t := by
  intro i hi
  have h := deficit_lower hη ha (hi.trans hr)
  have hc : ((n-k : ℕ) : ℝ) < r := by exact_mod_cast hr
  have hi' : (i : ℝ) < (n-k : ℕ) := by exact_mod_cast hi
  by_contra! hsmall
  have hl := Real.log_lt_log (ha i (hi.trans hr)) hsmall
  have hp : (r : ℝ) - (n-k : ℕ) < r - (i : ℝ) := by linarith
  have hu := mul_lt_mul_of_pos_left (sub_lt_sub_left hl (Real.log η)) (sub_pos.mpr (hi'.trans hc))
  have hv := mul_le_mul_of_nonneg_right hp.le (sub_nonneg.mpr hlog)
  linarith

end Divergent

end CircularLaw
