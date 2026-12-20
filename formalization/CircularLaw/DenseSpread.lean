import CircularLaw.DenseWindow

/-!
# Uniform spread of both left and deleted-row right approximate kernels
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

variable {N d M t : ℕ} {z : ℂ} {u δ : ℝ}

theorem permutation_size (c : Equiv.Perm (Fin N)) (x : RowSlice N d) :
    (visibleSupport c.toEmbedding x).card = d := by
  have hs : (visibleSupport c.toEmbedding x).map c.toEmbedding = x.val := by
    ext i
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    · intro hi
      exact ⟨c.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩,
        c.apply_symm_apply _⟩
  rw [← Finset.card_map (f := c.toEmbedding), hs, x.property]

theorem singleton_center (h : Band N d t z u δ) (hm : 0 < M)
    (c : Equiv.Perm (Fin N)) (e : Fin M ↪ Fin N) (x : Fin M → RowSlice N d)
    (v : EuclideanSpace ℂ (Fin N)) (w : ℂ)
    (hv : 1 ≤ (coordinateSpreadSet v (45*u)).card)
    (hr : ‖(diagonalEmbeddedShift (visible c.toEmbedding x) e z).toEuclideanLin v‖ ^ 2 ≤
      (u/2)^2) : 1 ≤ (deviations v w (9*u)).card := by
  have hu := h.switch
  by_contra! hsmall
  have hall (j : Fin N) : ‖v j - w‖ ≤ 9*u := by
    by_contra! hgt
    have hh : j ∈ deviations v w (9*u) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
    have := Finset.card_pos.mpr ⟨j, hh⟩
    omega
  have hw : 36*u ≤ ‖w‖ := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hv
    have ht := norm_sub_le_norm_sub_add_norm_sub (v j) w 0
    simp only [sub_zero] at ht
    linarith [hall j, (Finset.mem_filter.mp hj).2]
  let i : Fin M := ⟨0,hm⟩
  let A := diagonalEmbeddedShift (visible c.toEmbedding x) e z
  have hlow : u ≤ ‖A.toEuclideanLin v i‖ := by
    unfold A
    erw [shifted_entry, visible_sum]
    refine center_image_lower _ _ _ _ _ hu ?_ ?_ hw (hall _) (fun j _ => hall j)
    · rw [permutation_size]
      exact_mod_cast h.pos
    · rw [permutation_size]
      linarith [h.shift, norm_nonneg z]
  have hq := pow_le_pow_left₀ hu.le (hlow.trans (PiLp.norm_apply_le (A.toEuclideanLin v) i)) 2
  have := hq.trans hr
  nlinarith

theorem Band.right (h : Band (M+1) d t z u δ) (c : Equiv.Perm (Fin (M+1))) :
    uniformProbability (fun x : Fin M → RowSlice (M+1) d =>
      ¬Wide (diagonalEmbeddedShift (visible c.toEmbedding x) Fin.castSuccEmb z)
        Set.univ 1 t (45*u) δ ((u/2)^2)) ≤ spreadFailure (M+1) d 1 1 := by
  have hn := h.pop
  have hd := h.half
  have hmass := (mul_le_mul_of_nonneg_right (add_le_add
    (Nat.cast_le.mpr (show d ≤ M+1 by omega)) le_rfl) h.final.le).trans h.mass
  have hf := singleton_fits_right hn h.pos (by omega) (by omega) c.toEmbedding Fin.castSuccEmb z
    h.room ⟨rfl, hd⟩ h.switch h.final.le h.shrink hmass h.comp
  refine (uniformProbability_mono ?_).trans (hf.trans h.trial)
  intro x hx
  by_contra hno
  apply hx
  intro v hv hr w hw
  exact upgrade _ _ _ _ v hno (by have := h.room; omega)
    (by linarith [h.switch,h.shrink]) (hr.trans h.energy) w hw
    (singleton_center h (by omega : 0 < M) c Fin.castSuccEmb x v w hv hr)

theorem Band.left (h : Band N d t z u δ) :
    uniformProbability (fun x : RowSliceMatrix N d =>
      ¬Wide (diagonalEmbeddedShift (visible (Function.Embedding.refl _) x)ᴴ
        (Function.Embedding.refl _) z) {0} 1 t (45*u) δ ((u/2)^2)) ≤ spreadFailure N d 1 1 := by
  have hf := singleton_fits_left h.half z h.switch h.final.le h.mass h.comp
  refine (uniformProbability_mono ?_).trans (hf.trans h.trial)
  intro x hx
  by_contra hno
  apply hx
  intro v hv hr w hw
  obtain rfl : w = 0 := hw
  apply upgrade _ _ _ _ v hno (by have := h.room; omega)
    (by linarith [h.switch,h.shrink]) (hr.trans h.energy) 0 (Set.mem_singleton _)
  rw [deviations_zero]
  refine hv.trans (Finset.card_le_card ?_)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (show 9*u ≤ 45*u by linarith [h.switch]).trans (Finset.mem_filter.mp hi).2⟩

end Dense

end CircularLaw
