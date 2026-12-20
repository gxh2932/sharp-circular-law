import CircularLaw.LossTail
import CircularLaw.LossMoment

/-!
# Both signs of the logarithm at every density
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace LogLoss

open Divergent Dense

open scoped NNReal

def absTail {n : ℕ} (A : Square n) (T : ℝ) :=
  finiteMean (fun i => if T < |Real.log (orderedSquareSingularValues A i)| then
    |Real.log (orderedSquareSingularValues A i)| else 0)

theorem abs_term {s : ℝ≥0} (hs : 0 < (s : ℝ)) {T : ℝ} (ht : 0 < T) :
    (if T < |Real.log (s : ℝ)| then |Real.log (s : ℝ)| else 0) ≤
      (if T < hermitizationNegativeLog s then hermitizationNegativeLog s else 0) +
        4/T * (s : ℝ) := by
  rw [hermitizationNegativeLog]
  by_cases hl : Real.log (s : ℝ) ≤ 0
  · rw [abs_of_nonpos hl,max_eq_left (neg_nonneg.mpr hl)]
    exact le_add_of_nonneg_right (by positivity)
  have hp := lt_of_not_ge hl
  rw [max_eq_right (neg_nonpos.mpr hp.le),if_neg ht.not_gt,zero_add,abs_of_pos hp]
  split_ifs with h
  · have h0 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hs)
    rw [Real.log_sqrt hs.le] at h0
    have h1 : Real.log (s : ℝ) ^ 2 ≤ (2 * Real.sqrt (s : ℝ))^2 :=
      pow_le_pow_left₀ hp.le (by linarith) 2
    rw [mul_pow,Real.sq_sqrt hs.le] at h1
    rw [div_mul_eq_mul_div,le_div_iff₀ ht]
    nlinarith
  · positivity

theorem absolute_bound {n : ℕ} {A : Square n} (ha : A.det ≠ 0)
    {T : ℝ} (ht : 0 < T) :
    absTail A T ≤ empiricalNegativeLogTail (squareSingularValuesNNReal A) T +
      4/T * finiteMean (orderedSquareSingularValues A) := by
  rw [empiricalNegativeLogTail,empiricalNonnegativeMean,← finiteMean_const_mul,
    ← finiteMean_add]
  exact finiteMean_mono fun i => abs_term (s := squareSingularValuesNNReal A i)
    (square_singular_values_pos_of_det_ne_zero A ha i) ht

theorem Removable.absolute {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {X : ∀ n, Ω n → Square n}
    (h : Removable X) {K : ℝ} (hb : ∀ᶠ n in atTop, ∀ x,
      finiteMean (orderedSquareSingularValues (X n x)) ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      Tendsto (fun n => uniformProbability (fun x =>
        (X n x).det = 0 ∨ ε < absTail (X n x) T)) atTop (𝓝 0) := by
  obtain ⟨t,ht,ht'⟩ := h.tails (ε/2) (by positivity)
  refine ⟨max t (8*K/ε),ht.trans_le (le_max_left _ _),fun T hT => ?_⟩
  have hT' := (le_max_left _ _).trans hT
  have hpos := ht.trans_le hT'
  have he := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hT)
  have hh : 4/T * K ≤ ε/2 := by rw [div_mul_eq_mul_div,div_le_iff₀ hpos]; linarith
  refine squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _) ?_ (ht' T hT')
  filter_upwards [hb] with n hn
  apply uniformProbability_mono
  intro x hx
  by_cases ha : (X n x).det = 0
  · exact Or.inl ((square_singular_has_zero_iff_det_zero _).mpr ha)
  have hu := (mul_le_mul_of_nonneg_left (hn x) (by positivity : 0 ≤ 4/T)).trans hh
  right
  linarith [absolute_bound ha hpos,hx.resolve_left ha]

end LogLoss

end CircularLaw
