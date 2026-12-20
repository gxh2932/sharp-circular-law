import CircularLaw.DivInductionSetup

/-!
# Restricting the law of a square sample to its initial corners
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {M N d s k n : ℕ} {z : ℂ}

def array (A : Matrix (Fin M) (Fin M) ℂ) (i j : ℕ) :=
  if hi : i < M then if hj : j < M then A ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

theorem array_corner (A : Matrix (Fin M) (Fin M) ℂ) :
    corner (array A) M = A := by
  ext i j
  simp [corner,block,array,i.isLt,j.isLt]

theorem sample_corner (f : Fin M ↪ Fin N) (hs : s ≤ M) (z : ℂ) (x : Fin M → RowSlice N d) :
    corner (array (sample f z x)) s =
      sample ((Fin.castLEEmb hs).trans f) z (fun i => x (Fin.castLEEmb hs i)) := by
  ext i j
  simp [corner,block,array,i.isLt.trans_le hs,j.isLt.trans_le hs,sample_apply,
    Fin.ext_iff]
  rfl

theorem corner_probability (hd : d ≤ N) (f : Fin M ↪ Fin N) (hs : s ≤ M) (z : ℂ)
    (E : Matrix (Fin s) (Fin s) ℂ → Prop) {p : ℝ}
    (he : uniformProbability (fun x : Fin s → RowSlice N d =>
      E (sample ((Fin.castLEEmb hs).trans f) z x)) ≤ p) :
    uniformProbability (fun x : Fin M → RowSlice N d =>
      E (corner (array (sample f z x)) s)) ≤ p := by
  letI := rowSlice_nonempty hd
  simp only [sample_corner f hs]
  have hu := prob_restrict (Fin.castLEEmb hs) he
  exact hu

theorem Ready.bad_law (h : Ready n d z) (p : Prefix n d M N k) (hk : k < bulkRank n d)
    (f : Fin M ↪ Fin N)
    (hc : ∀ s, start M k ≤ s → s + reserve k ≤ M → Coarser n s d k z) :
    uniformProbability (fun x : Fin M → RowSlice N d =>
      reserve k < badPairs (array (sample f z x)) (start M k) (steps k)
        (reserve k) (gate n k) (floorRidge n d k) (cap d)) ≤ 1/16 := by
  let E := fun i (x : Fin M → RowSlice N d) =>
    pairMiss (corner (array (sample f z x)) (start M k+i+1)) (reserve k)
      (gate n k) (floorRidge n d k) (cap d)
  have hr := h.rank p
  have hM := (h.geometry p).1
  have hr0 : 0 < reserve k := by unfold reserve; omega
  apply count_risk (Finset.range (steps k)) E _ (p := 1/4096) hr0
  · intro i hi
    have hu : start M k + i + reserve k ≤ M := by
      rw [Finset.mem_range] at hi
      unfold steps at hi
      unfold start
      omega
    have hl : start M k ≤ start M k + i := by omega
    have hg := h.stage p hk hl hu
    have hb := h.block N (by have := hg.half; have := hg.rows; omega) k p.lower hk
    have hd : d ≤ N := by have := hg.degree_visible; omega
    apply corner_probability hd f (show start M k+i+1 ≤ M by omega) z
      (fun A => pairMiss A (reserve k) (gate n k) (floorRidge n d k) (cap d))
    exact hg.pair_law hb _ (hc _ hl hu) h.cost
  · exact fun _ hx => hx.le
  · rw [Finset.card_range]
    have he : (steps k:ℝ) ≤ 256 * reserve k := by
      exact_mod_cast (show steps k ≤ 256 * reserve k by unfold steps reserve; omega)
    linarith only [he]

end Divergent

end CircularLaw
