import CircularLaw.DivRightEntropy
import CircularLaw.SourceGraphGap

/-!
# Uniform shift-aware expansion at every positive seed size
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw.Divergent

open scoped NNReal

theorem visible_uniform_expansion {N M C d k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (a : Fin C ↪ Fin N) (e : Fin M ↪ Fin C) {β u K : ℝ}
    (hd : Real.exp 64 ≤ d) (hK : 0 ≤ K) (hu : 4 * (d : ℝ) * u ≤ N)
    (hfixed : ∀ ell : ℕ, 0 < ell → 4 * d * ell ≤ N →
      (finiteUniformMeasure (Fin M → RowSlice N d)).real {x |
        ∃ S : Finset (Fin C), S.card = ell ∧
          ((matrixUniqueNeighbourhood (visible a x) e β S).card : ℝ) <
            sourceGraphExpansion N d ell} ≤ K * Real.exp (-(d : ℝ) * ell / 16)) :
    uniformProbability (fun x : Fin M → RowSlice N d =>
      ¬ MatrixUniqueExpansionBudget (visible a x) e β N d k u) ≤
      2 * K * Real.exp (-(d : ℝ) * k / 16) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  let q : ℝ≥0 := ⟨2 * (d : ℝ) / N, by positivity⟩
  have he (l : ℕ) : (l : ℝ) * q ≤ 1 / 2 ↔ 4 * d * l ≤ N := by
    change (l : ℝ) * (2 * (d : ℝ) / N) ≤ 1 / 2 ↔ _
    rw [← mul_div_assoc, div_le_iff₀ hn]
    have hc : 4 * (d : ℝ) * l ≤ N ↔ 4 * d * l ≤ N := by norm_cast
    rw [← hc]
    constructor <;> intro h <;> linarith
  have h := small_set_cardinality_failure_to_uniform
    (finiteUniformMeasure (Fin M → RowSlice N d)) hk q hd hK
    (fun x S => ((matrixUniqueNeighbourhood (visible a x) e β S).card : ℝ))
    (fun ell hell hs => hfixed ell hell ((he ell).mp hs))
  rw [finiteUniformMeasure_real] at h
  refine (uniformProbability_mono ?_).trans h
  intro x hx
  unfold MatrixUniqueExpansionBudget at hx
  push Not at hx
  obtain ⟨S, hkS, hSu, hbad⟩ := hx
  refine ⟨S, by exact_mod_cast hkS, (he S.card).mpr ?_, hbad⟩
  exact_mod_cast (mul_le_mul_of_nonneg_left hSu (by positivity : 0 ≤ 4 * (d : ℝ))).trans hu

theorem visible_square_expansion {N M d k : ℕ} (hN : 0 < N) (hMN : M ≤ N)
    (hk : 0 < k) (hRows : 3 * (N : ℝ) / 4 ≤ M) (hdN : d ≤ N)
    (a : Fin M ↪ Fin N) {β u : ℝ} (hβ : β ≤ 1)
    (hd : Real.exp 64 ≤ d) (hu : 4 * (d : ℝ) * u ≤ N) :
    uniformProbability (fun x : Fin M → RowSlice N d =>
      ¬ MatrixUniqueExpansionBudget (visible a x) (Function.Embedding.refl _) β N d k u) ≤
      2 * Real.exp (-(d : ℝ) * k / 16) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  let p : ℝ≥0 := ⟨(d : ℝ) / N, by positivity⟩
  have he : (d : ℝ) = (N : ℝ) * p := by
    change (d : ℝ) = (N : ℝ) * ((d : ℝ) / N)
    field_simp
  have hr := visible_uniform_expansion hN hk a (Function.Embedding.refl _) (β := β)
    hd (by norm_num : (0 : ℝ) ≤ 1) hu
    (fun ell hell hs => by
      rw [one_mul]
      exact visible_ambient_square_small_cardinality_expansion_failure
        hN hMN hell hRows hdN a p he hd hs hβ)
  norm_num only [mul_one, Nat.reduceMul, show (2 : ℝ) * 2 = 4 by norm_num] at hr
  exact hr

theorem visible_rectangular_expansion {N M d k : ℕ} (hN : 0 < N) (hMN : M ≤ N)
    (hk : 0 < k) (hRows : 3 * (N : ℝ) / 4 ≤ M) (hdN : d ≤ N)
    (a : Fin (M + 1) ↪ Fin N) {β u : ℝ} (hβ : β ≤ 1)
    (hd : Real.exp 64 ≤ d) (hu : 4 * (d : ℝ) * u ≤ N) :
    uniformProbability (fun x : Fin M → RowSlice N d =>
      ¬ MatrixUniqueExpansionBudget (visible a x) Fin.castSuccEmb β N d k u) ≤
      4 * Real.exp (-(d : ℝ) * k / 16) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  let p : ℝ≥0 := ⟨(d : ℝ) / N, by positivity⟩
  have he : (d : ℝ) = (N : ℝ) * p := by
    change (d : ℝ) = (N : ℝ) * ((d : ℝ) / N)
    field_simp
  have hr := visible_uniform_expansion hN hk a Fin.castSuccEmb (β := β)
    hd (by norm_num : (0 : ℝ) ≤ 2) hu
    (fun ell hell hs => by
      exact visible_ambient_rectangular_small_cardinality_expansion_failure
        hN hMN hell hRows hdN a p he hd hs hβ)
  norm_num only [mul_one, Nat.reduceMul, show (2 : ℝ) * 2 = 4 by norm_num] at hr
  exact hr

end CircularLaw.Divergent
