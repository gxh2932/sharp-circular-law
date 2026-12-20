import CircularLaw.DivFlatProbability

/-!
# Uniform lower bounds on the probability of failure for bounded smaller degree
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped ENNReal
variable {n d D : ℕ}

theorem many_flat (hd : d ≤ n) (hn : 0 < n) (hD : 2*D ≤ n) (h : min d (n-d) ≤ D) :
    ∃ c : ℂ, 4 * atomRadius D ≤ uniformProbability (fun x : RowSliceMatrix n d =>
      4 * atomRadius D * n ≤ ((flat c x).card : ℝ)) := by
  letI := rowSlice_nonempty hd
  obtain ⟨c,hc⟩ := flat_chance hd hn hD h
  refine ⟨c,?_⟩
  let r := atomRadius D
  have hr : 0 < r := atomRadius_pos _
  let E := fun x : RowSliceMatrix n d => 4*r*n ≤ ((flat c x).card:ℝ)
  have hb : 8*r*n ≤ finiteMean (fun x : RowSliceMatrix n d => ((flat c x).card:ℝ)) := by
    have he := mean_count Finset.univ (flat (n := n) (d := d) c)
    simp only [Finset.univ_inter] at he
    rw [he]
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => hc i))
    simp [r,mul_comm]
  have he (x : RowSliceMatrix n d) :
      ((flat c x).card:ℝ) ≤ 4*r*n + n*(if E x then (1:ℝ) else 0) := by
    split
    · have hh : ((flat c x).card:ℝ) ≤ n := by
        exact_mod_cast (show (flat c x).card ≤ n by simpa using Finset.card_le_univ (flat c x))
      linarith only [hh,show 0 ≤ r*(n:ℝ) by positivity]
    · rename_i ha
      exact (le_of_not_ge ha).trans_eq (by ring)
  have hu := finiteMean_mono he
  rw [finiteMean_add,finiteMean_const,finiteMean_const_mul,finiteMean_indicator] at hu
  change 4*r ≤ uniformProbability E
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  linarith only [hu,hb]

theorem flat_obstruction (hd : d ≤ n) (hn : 0 < n) (hD : 2*D ≤ n) (h : min d (n-d) ≤ D)
    (hr : 1 ≤ atomRadius D * n) :
    4 * atomRadius D ≤ uniformProbability (fun x : RowSliceMatrix n d =>
      ENNReal.ofReal (atomRadius D ^ 2) <
        boundedLipschitzDistance (empiricalSpectralMeasure (normalizedMatrix x)) circularMeasure) := by
  obtain ⟨c,hc⟩ := many_flat hd hn hD h
  apply hc.trans
  apply uniformProbability_mono
  intro x hx
  have he := flat_multiplicity (normalizedMatrix x) (flat c x)
    ((↑(Real.sqrt (bulkScaleSq n d)) : ℂ)⁻¹ * c) (by
      intro j hj i
      have hh := (Finset.mem_filter.mp hj).2 i
      simp only [normalizedMatrix,Matrix.smul_apply,sliceMatrix,hh,smul_eq_mul])
  have hh : ((flat c x).card:ℝ) ≤ ((normalizedMatrix x).charpoly.roots.count 0:ℝ)+1 := by
    exact_mod_cast he
  apply atom_gap _ (atomRadius_pos _) (atomRadius_le _)
  rw [zero_mass, le_div_iff₀ (by positivity)]
  linarith only [hx,hh,hr]

theorem necessary {a : ℕ → ℕ} (hv : ∀ᶠ n in atTop, a n ≤ n) (hc : CircularConvergence a) :
    Tendsto (fun n => min (a n) (n-a n)) atTop atTop := by
  apply tendsto_atTop.2
  intro D
  have hp := atomRadius_pos D
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hv,eventually_gt_atTop 0,eventually_ge_atTop (2*D),
    (hn.const_mul_atTop hp).eventually_ge_atTop 1,
    (hc _ (sq_pos_of_pos hp)).eventually (gt_mem_nhds (show 0 < 4*atomRadius D by positivity))]
    with n hd hn hD hr he
  by_contra h
  exact he.not_ge (flat_obstruction hd hn hD (le_of_not_ge h) hr)

end Divergent

end CircularLaw
