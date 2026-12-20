import CircularLaw.DivRightSpread
import CircularLaw.RowSliceNonAlmostMinimumBound
import CircularLaw.FiniteUniformEmbeddingRestriction

/-!
# Leave-one-out normals on the original product of row slices
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {N d t : ℕ} {z : ℂ} {a δ b : ℝ}

theorem unit_seed (x : EuclideanSpace ℂ (Fin N))
    (hx : ‖x‖ = 1) (h : (N : ℝ) * a ^ 2 < 1) :
    1 ≤ (coordinateSpreadSet x a).card := by
  by_contra! hsmall
  have hle (i : Fin N) : ‖x i‖ ≤ a := by
    by_contra! hgt
    have hm : i ∈ coordinateSpreadSet x a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
    have := Finset.card_pos.mpr ⟨i,hm⟩
    omega
  apply h.not_ge
  calc
    1 = ‖x‖ ^ 2 := by rw [hx, one_pow]
    _ = ∑ i, ‖x i‖ ^ 2 := EuclideanSpace.norm_sq_eq x
    _ ≤ ∑ _i : Fin N, a ^ 2 :=
      Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hle i) _)
    _ = _ := by simp

theorem many_deviations_nonalmost (x : EuclideanSpace ℂ (Fin N)) (π : Equiv.Perm (Fin N))
    {p ρ : ℝ} (hr : ρ / Real.sqrt N < δ) (ht : p * N ≤ t)
    (h : ∀ w, t ≤ (deviations (WithLp.toLp 2 (fun i => x (π i))) w δ).card) :
    sourceNonAlmostConstant p ρ x := by
  intro w
  let T := Finset.univ.filter (fun i => ‖x i - w‖ ≤ ρ / Real.sqrt N)
  let S := deviations (WithLp.toLp 2 (fun i => x (π i))) w δ
  have hsub : S.map π.toEmbedding ⊆ Tᶜ := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    have hlarge : δ ≤ ‖x (π i) - w‖ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_compl.mpr (fun hm => hr.not_ge (hlarge.trans (Finset.mem_filter.mp hm).2))
  have hc := (h w).trans ((Finset.card_map (f := π.toEmbedding) (s := S)).symm.le.trans
    (Finset.card_le_card hsub))
  rw [Finset.card_compl, Fintype.card_fin] at hc
  have hTN : T.card ≤ N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hc' : (t : ℝ) + T.card ≤ N := by exact_mod_cast (show t + T.card ≤ N by omega)
  change (T.card : ℝ) ≤ _
  linarith

def omitRows (π : Equiv.Perm (Fin (N+1))) : Fin N ↪ Fin (N+1) :=
  Fin.castSuccEmb.trans π.toEmbedding

theorem omit_shift (π : Equiv.Perm (Fin (N+1))) (x : RowSliceMatrix (N+1) d)
    (y : EuclideanSpace ℂ (Fin (N+1))) (i : Fin N) :
    (diagonalEmbeddedShift (visible π.toEmbedding (fun j => x (omitRows π j)))
      Fin.castSuccEmb z).toEuclideanLin (WithLp.toLp 2 (fun j => y (π j))) i =
      (fullShiftedSliceMatrix z x).toEuclideanLin y (omitRows π i) := by
  have he : ∀ j, diagonalEmbeddedShift (visible π.toEmbedding (fun j => x (omitRows π j)))
      Fin.castSuccEmb z i j = fullShiftedSliceMatrix z x (omitRows π i) (π j) := by
    intro j
    simp [fullShiftedSliceMatrix, diagonalEmbeddedShift, visible, sliceMatrix,
      Matrix.one_apply, omitRows]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, he, WithLp.ofLp_toLp]
  exact Equiv.sum_comp π (fun j => fullShiftedSliceMatrix z x (omitRows π i) j * y j)

theorem omit_normal (π : Equiv.Perm (Fin (N+1))) (x : RowSliceMatrix (N+1) d)
    {p ρ : ℝ} (hseed : ((N+1 : ℕ) : ℝ) * a ^ 2 < 1) (hb : 0 ≤ b)
    (hr : ρ / Real.sqrt (N+1 : ℕ) < δ) (ht : p * (N+1 : ℕ) ≤ t)
    (h : Wide (diagonalEmbeddedShift (visible π.toEmbedding (fun i => x (omitRows π i)))
      Fin.castSuccEmb z) Set.univ 1 t a δ b) :
    ¬sourceLeaveOneOutAlmostConstantKernelFailure z x (π (Fin.last N)) p ρ := by
  rintro ⟨y, hy, hn, hk⟩
  let v : EuclideanSpace ℂ (Fin (N+1)) := WithLp.toLp 2 (fun j => y (π j))
  have hv : ‖v‖ = 1 := by
    have hs : ‖v‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp π (fun j => ‖y j‖ ^ 2)
    nlinarith [norm_nonneg v]
  have hz : (diagonalEmbeddedShift (visible π.toEmbedding (fun i => x (omitRows π i)))
      Fin.castSuccEmb z).toEuclideanLin v = 0 := by
    ext i
    apply (omit_shift π x y i).trans
    exact hk (omitRows π i) (fun he => Fin.castSucc_ne_last i (π.injective he))
  apply hn
  apply many_deviations_nonalmost y π hr ht
  intro w
  exact h v (unit_seed v hv hseed) (by erw [hz]; simpa using hb)
    w (Set.mem_univ _)

end Divergent

end CircularLaw
