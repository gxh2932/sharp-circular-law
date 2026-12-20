import CircularLaw.DivWideProbability

/-!
# Right spread in square and one-column-wide windows
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {M N d k s t : ℕ} {z : ℂ} {a u δ b L D : ℝ}

theorem wide_right_square (h : Window N M d k s t z a u δ b L D) (c : Fin M ↪ Fin N) :
    uniformProbability (fun x : Fin M → RowSlice N d =>
      ¬Wide (diagonalEmbeddedShift (visible c x) (Function.Embedding.refl _) z)
        Set.univ k t a δ b) ≤ spreadFailure N d k s := by
  apply wide_right_of_expansion h le_rfl h.rows c (Function.Embedding.refl _)
  have hn := h.population
  have hr := h.near
  have hs := h.hsize
  have hr' : 3 * (N : ℝ) / 4 ≤ M := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    exact_mod_cast (show 3 * N ≤ M * 4 by omega)
  have hu : 4 * (d : ℝ) * s ≤ N := by exact_mod_cast (show 4 * d * s ≤ N by nlinarith)
  exact (visible_square_expansion (by omega : 0 < N) h.rows h.seed hr' h.degree c
    (le_rfl : (1 : ℝ) ≤ 1) h.large hu).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)

theorem wide_right_rect (h : Window N M d k s t z a u δ b L D)
    (c : Fin (M+1) ↪ Fin N) :
    uniformProbability (fun x : Fin M → RowSlice N d =>
      ¬Wide (diagonalEmbeddedShift (visible c x) Fin.castSuccEmb z)
        Set.univ k t a δ b) ≤ spreadFailure N d k s := by
  have hc : M+1 ≤ N := by simpa using Fintype.card_le_of_embedding c
  apply wide_right_of_expansion h (by omega) hc c Fin.castSuccEmb
  have hn := h.population
  have hr := h.near
  have hs := h.hsize
  have hr' : 3 * (N : ℝ) / 4 ≤ M := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    exact_mod_cast (show 3 * N ≤ M * 4 by omega)
  have hu : 4 * (d : ℝ) * s ≤ N := by exact_mod_cast (show 4 * d * s ≤ N by nlinarith)
  exact visible_rectangular_expansion (by omega : 0 < N) h.rows h.seed hr' h.degree c
    (le_rfl : (1 : ℝ) ≤ 1) h.large hu

end Divergent

end CircularLaw
