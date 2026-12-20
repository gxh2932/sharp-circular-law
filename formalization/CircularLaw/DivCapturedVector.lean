import CircularLaw.DivTrimAverage

/-!
# Small perturbations preserve enough large coordinates to force a sampled hit
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {s n N d k : ℕ} {z : ℂ}

def boxLevel (n N k : ℕ) := damp n k / Real.sqrt N / 8

namespace Stage

theorem box_pos (h : Stage n N s d k z) : 0 < boxLevel n N k := by
  have := h.regime.population
  have := damp_pos n k
  unfold boxLevel
  positivity

theorem box_gap (h : Stage n N s d k z) :
    (3*damp n k ^ 3)^2 < k * boxLevel n N k ^ 2 := by
  have hn := h.regime.population
  have hw := damp_pos n k
  have he := mul_le_mul_of_nonneg_right
    (show (N:ℝ) ≤ n by exact_mod_cast h.population) hw.le
  have he' : damp n k ^ 4 ≤ damp n k := by
    simpa using pow_le_pow_of_le_one hw.le (damp_le n k) (by decide : (1:ℕ) ≤ 4)
  have hh : 576*(N:ℝ)*damp n k^4 < k := by
    linarith only [he,mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) N),
      h.toScale.reserve_light,show 0 < (N:ℝ)*damp n k by positivity]
  unfold boxLevel
  rw [div_pow,div_pow,Real.sq_sqrt (by positivity)]
  field_simp
  linarith only [hh]

theorem small_region (h : Stage n N s d k z) (v : EuclideanSpace ℂ (Fin s))
    (hv : ‖v‖ ≤ 3*damp n k ^ 3) :
    (coordinateSpreadSet v (boxLevel n N k)).card < k := by
  have he := (coordinate_spread_set_energy_lower v h.box_pos.le).trans_lt
    ((pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_lt h.box_gap)
  exact Nat.cast_lt.mp ((mul_lt_mul_iff_left₀ (sq_pos_of_pos h.box_pos)).mp he)

theorem retained_region (h : Stage n N s d k z) (v y : EuclideanSpace ℂ (Fin s))
    (hv : wideSize N ≤ (coordinateSpreadSet v (damp n k / Real.sqrt N)).card)
    (hy : ‖v-y‖ ≤ 2*damp n k^3) :
    beta * N / 2 ≤ (region y (boxLevel n N k)).card := by
  let r := boxLevel n N k
  let T := coordinateSpreadSet v (damp n k / Real.sqrt N)
  let E := coordinateSpreadSet (v-y) r
  have hsub : T ⊆ region y r ∪ E := by
    intro i hi
    by_contra hu
    rw [Finset.mem_union,not_or,region_mem] at hu
    have h₁ := norm_le_of_inside hu.1
    have h₂ : ‖v i - y i‖ < r := by
      simpa only [E,coordinateSpreadSet,Finset.mem_filter,Finset.mem_univ,true_and,PiLp.sub_apply,
        not_le] using hu.2
    have ht : damp n k / Real.sqrt N ≤ ‖v i‖ := (Finset.mem_filter.mp hi).2
    have he : damp n k / Real.sqrt N = 8*r := by unfold r boxLevel; ring
    have : 0 < r := h.box_pos
    linarith only [he,ht,h₁,h₂,this,norm_le_norm_sub_add (v i) (y i)]
  have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have ha : E.card < k := h.small_region _ (by linarith [pow_pos (damp_pos n k) 3])
  have hc : (wideSize N : ℝ) ≤ (region y (boxLevel n N k)).card + (k:ℝ) := by
    exact_mod_cast (hv.trans (hh.trans (Nat.add_le_add_left ha.le _)))
  linarith only [hc,wideSize_lower N,h.small]

theorem capture_impossible (h : Stage n N s d k z) (I : Finset (Fin s))
    (U : Submodule ℂ (EuclideanSpace ℂ (Fin s))) (hc : Captures U (boxLevel n N k) N k I)
    (v : EuclideanSpace ℂ (Fin s))
    (hv : wideSize N ≤ (coordinateSpreadSet v (damp n k / Real.sqrt N)).card)
    (hm : ‖mask I v‖ ≤ damp n k^5)
    {y : EuclideanSpace ℂ (Fin s)} (hy : y ∈ U) (he : ‖v-y‖ ≤ 2*damp n k^3) : False := by
  have hq := hc y hy (h.retained_region v y hv he)
  have hsub : region y (boxLevel n N k) ∩ I ⊆ coordinateSpreadSet (mask I y) (boxLevel n N k) := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hi
    apply Finset.mem_filter.mpr
    rw [mask_at,if_pos h₂]
    exact ⟨Finset.mem_univ _, ((region_mem _ _ _).mp h₁).norm.le⟩
  have ht := (mask_norm_le I (v-y)).trans he
  rw [map_sub] at ht
  have hb := pow_le_pow_of_le_one (damp_pos n k).le (damp_le n k) (by decide : (3:ℕ) ≤ 5)
  have hs : ‖mask I y‖ ≤ 3*damp n k^3 := by
    have hu := norm_sub_le (mask I v) (mask I v - mask I y)
    rw [sub_sub_cancel] at hu
    linarith
  exact (h.small_region _ hs).not_ge (hq.trans (Finset.card_le_card hsub))

end Stage

end Divergent

end CircularLaw
