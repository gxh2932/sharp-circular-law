import CircularLaw.DivCenterSpread

/-!
# Finite parameters for the first spread upgrade
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

/-- All coordinates of a near-kernel vector may depend on the matrix.
This predicate quantifies over them after the successful event is fixed. -/
def Wide {ι ρ : Type*} [Fintype ι] [Fintype ρ] (A : Matrix ρ ι ℂ) (C : Set ℂ)
    (k t : ℕ) (a δ b : ℝ) : Prop :=
  ∀ v : EuclideanSpace ℂ ι, k ≤ (coordinateSpreadSet v a).card →
    ‖A.toEuclideanLin v‖ ^ 2 ≤ b → ∀ w ∈ C, t ≤ (deviations v w δ).card

/-- The seed rank is k, the end of the graph expansion is s, and t is the
target number of separated coordinates. N is the full sampling population
and M the number of exposed rows. -/
structure Window (N M d k s t : ℕ) (z : ℂ) (a u δ b L D : ℝ) : Prop where
  population : 2 ≤ N
  rows : M ≤ N
  near : 512 * (N-M) ≤ N
  smallLoss : 4 * (N-M) ≤ d*k
  pairLoss : 4 * (N+1) ≤ 4*M + d*s
  large : Real.exp 64 ≤ d
  degree : d ≤ N
  seed : 0 < k
  expand : 0 < s
  cap : Real.exp 128 * d * s ≤ N
  maxLog : Real.log ((N : ℝ)/s) ≤ d
  tilt : CompressionBudget N d s t L
  target : 8 * t ≤ N
  shift : 1 ≤ ‖z‖
  shiftTop : 16 * ‖z‖ ≤ d
  initial : 0 < a
  switch : 0 < u
  final : 0 < δ
  Dlarge : (d : ℝ) ≤ D
  cost : (M : ℝ) * d ≤ ((d : ℝ) * s / 8) * D
  tolerance : (D + ‖z‖) * δ ≤ u
  growth : 45*u ≤ a * growthFactor N d k
  initialEnergy : b < sourceGraphExpansion N d k * (a * growthFactor N d k) ^ 2 / 8
  finalEnergy : b ≤ (t : ℝ) * u ^ 2

namespace Window
variable {M N d k s t : ℕ} {z : ℂ} {a u δ b L D : ℝ}

theorem hd (h : Window N M d k s t z a u δ b L D) : 512 ≤ d := by
  have hh := large_expansion_degree_exp_lower.trans h.large
  exact_mod_cast (show (512 : ℝ) ≤ d by linarith)

theorem hsize (h : Window N M d k s t z a u δ b L D) : 128 * d * s ≤ N := by
  have hh := mul_le_mul_of_nonneg_right
    (show (128 : ℝ) ≤ Real.exp 128 by linarith [Real.add_one_le_exp 128])
    (by positivity : 0 ≤ (d : ℝ) * s)
  exact_mod_cast (show 128 * (d : ℝ) * s ≤ N by linarith [h.cap])

theorem scale (h : Window N M d k s t z a u δ b L D) :
    128 ≤ Real.log ((N : ℝ) / ((d : ℝ) * s)) := by
  have hd := h.hd
  have hs := h.expand
  rw [Real.le_log_iff_exp_le (by have hn := h.population; positivity),
    le_div_iff₀ (by positivity), ← mul_assoc]
  exact h.cap

theorem log_s (h : Window N M d k s t z a u δ b L D) :
    1 ≤ Real.log ((N : ℝ) / s) := by
  have hd := h.hd
  have hs := h.expand
  have hn := h.population
  refine (show (1 : ℝ) ≤ 128 by norm_num).trans (h.scale.trans ?_)
  apply Real.log_le_log (by positivity)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ d by omega))

theorem seed_spread {B : ℕ} (h : Window N M d k s t z a u δ b L D)
    (hMB : M ≤ B) (hBN : B ≤ N) (P : Matrix (Fin M) (Fin B) ℂ)
    (e : Fin M ↪ Fin B) (hP : ∀ i j, ‖P i j‖ ≤ 1)
    (hCol : MatrixColumnDegreeBudget P 8 N d)
    (hUni : MatrixUniqueExpansionBudget P e 1 N d k s)
    (v : EuclideanSpace ℂ (Fin B)) (hseed : k ≤ (coordinateSpreadSet v a).card)
    (hres : ‖(diagonalEmbeddedShift P e z).toEuclideanLin v‖ ^ 2 ≤ b) :
    s ≤ (coordinateSpreadSet v (45*u)).card := by
  have hn := h.population
  have hM := h.near
  have hd := h.hd
  have ht := h.target
  have hs := h.tilt.sizes
  have hg := grow P e z v (by omega : 0 < N) hBN (by omega : 32 ≤ d) h.seed h.expand h.log_s
    (by omega) h.shift (by linarith [h.shiftTop, norm_nonneg z]) hP hCol hUni
    h.initial hseed (hres.trans_lt h.initialEnergy)
  apply hg.trans
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.growth.trans (Finset.mem_filter.mp hi).2⟩

end Window

theorem upgrade {M B s t : ℕ} (P : Matrix (Fin M) (Fin B) ℂ)
    (e : Fin M ↪ Fin B) (z : ℂ) (C : Set ℂ) (v : EuclideanSpace ℂ (Fin B))
    {u δ : ℝ} (hfit : ¬Fits P e z C s t u δ)
    (htB : t ≤ B) (hδ : δ ≤ 9*u)
    (hres : ‖(diagonalEmbeddedShift P e z).toEuclideanLin v‖ ^ 2 ≤ (t : ℝ) * u ^ 2)
    (w : ℂ) (hw : w ∈ C) (hseed : s ≤ (deviations v w (9*u)).card) :
    t ≤ (deviations v w δ).card := by
  by_contra! h
  obtain ⟨S, hS, hs⟩ := Finset.exists_subset_card_eq hseed
  obtain ⟨T, hT, ht⟩ := Finset.exists_superset_card_eq h.le
    (show t ≤ Fintype.card (Fin B) by simpa using htB)
  have hl (i : Fin B) (hi : i ∈ S) : 9*u ≤ ‖v i - w‖ := (Finset.mem_filter.mp (hS hi)).2
  apply hfit
  refine ⟨S, T, hs, ht, ?_, v, ⟨w, hw, hl, ?_⟩, hres⟩
  · intro i hi
    exact hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hδ.trans (hl i hi)⟩)
  · intro j hj
    exact le_of_not_gt (fun hh => hj (hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.le⟩)))

end Divergent

end CircularLaw
