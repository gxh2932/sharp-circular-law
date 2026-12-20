import CircularLaw.DivRightWitness
import CircularLaw.RowSliceEdgeTails
import CircularLaw.BernoulliColumnDegreeBudget
import CircularLaw.HeavyRowsFromColumnDegree

/-!
# Volume bounds for every visible column set
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw.Divergent

open scoped Matrix

theorem visible_degree_sum {M N d : ℕ} {ι : Type*} (a : ι ↪ Fin N)
    (x : Fin M → RowSlice N d) (T : Finset ι) :
    ∑ j ∈ T, ((matrixColumnSupport (visible a x) j).card : ℝ) =
      rowSliceEdgeCount Finset.univ (T.map a) x := by
  rw [rowSliceEdgeCount_eq_intersection_sum]
  have hi (i : Fin M) : (x i).val ∩ T.map a =
      (T.filter (fun j => a j ∈ (x i).val)).map a := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨hj, l, hl, rfl⟩
      exact ⟨l, ⟨hl, hj⟩, rfl⟩
    · rintro ⟨l, ⟨hl, hj⟩, rfl⟩
      exact ⟨hj, l, hl, rfl⟩
  simp only [hi, Finset.card_map, matrixColumnSupport, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : a j ∈ (x i).val <;> simp [visible, rowEntry, hj]

theorem visible_degree_tail {M N d : ℕ} {ι : Type*} (a : ι ↪ Fin N)
    (hN : 0 < N) (hdN : d ≤ N) (hRows : M ≤ N) (T : Finset ι) (t : ℝ) :
    (finiteUniformMeasure (Fin M → RowSlice N d)).real {x |
      t < ∑ j ∈ T, ((matrixColumnSupport (visible a x) j).card : ℝ)} ≤
      Real.exp ((T.card : ℝ) * d * (Real.exp 1 - 1) - t) := by
  rw [finiteUniformMeasure_real]
  refine (uniformProbability_mono (F := fun x => t ≤ rowSliceEdgeCount Finset.univ (T.map a) x)
    (fun x hx => le_trans (le_of_lt hx) (visible_degree_sum a x T).le)).trans ?_
  apply (rowSliceEdge_upper_laplace_tail hN hdN Finset.univ (T.map a)
    (by norm_num : (0 : ℝ) ≤ 1) t).trans
  rw [one_mul]
  apply Real.exp_le_exp.mpr
  apply sub_le_sub_right
  simp only [rowSliceEdgeMean, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hr : (M : ℝ) ≤ N := by exact_mod_cast hRows
  have he : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
  apply mul_le_mul_of_nonneg_right _ he
  calc
    _ ≤ ((d : ℝ) / N) * (N * (T.card : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (by positivity)) (by positivity)
    _ = _ := by field_simp

theorem visible_subset_failure
    {ι : Type*} [Fintype ι]
    {M N d ell : ℕ} (a : ι ↪ Fin N) (hN : 0 < N) (hdN : d ≤ N) (hRows : M ≤ N)
    (hCols : Fintype.card ι ≤ N) (hell : 0 < ell) (hellCols : ell ≤ Fintype.card ι)
    (hd : 1 ≤ (d : ℝ)) :
    (finiteUniformMeasure (Fin M → RowSlice N d)).real {x | ∃ T : Finset ι, T.card = ell ∧
      8 * (ell : ℝ) * (d + Real.log ((N : ℝ) / ell)) <
        ∑ j ∈ T, ((matrixColumnSupport (visible a x) j).card : ℝ)} ≤
      Real.exp (-3 * Real.log (N : ℝ)) * Real.exp (-2 * (d : ℝ) * ell) := by
  let S := (Finset.univ : Finset ι).powersetCard ell
  let U := (ell : ℝ) * d * (Real.exp 1 - 1) - 8 * ell * (d + Real.log ((N : ℝ) / ell))
  let E := fun T : Finset ι => {x : Fin M → RowSlice N d |
    8 * (ell : ℝ) * (d + Real.log ((N : ℝ) / ell)) <
      ∑ j ∈ T, ((matrixColumnSupport (visible a x) j).card : ℝ)}
  have hFixed (T : Finset ι) (hT : T ∈ S) :
      (finiteUniformMeasure (Fin M → RowSlice N d)).real (E T) ≤ Real.exp U := by
    have hCard : T.card = ell := (Finset.mem_powersetCard.mp hT).2
    have h := visible_degree_tail a hN hdN hRows T
      (8 * (ell : ℝ) * (d + Real.log ((N : ℝ) / ell)))
    rw [hCard] at h
    exact h
  have hEventEq : {x : Fin M → RowSlice N d | ∃ T : Finset ι, T.card = ell ∧ x ∈ E T} =
      ⋃ T ∈ S, E T := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨T, hCard, hx⟩
      exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hCard⟩, hx⟩
    · rintro ⟨T, hT, hx⟩
      exact ⟨T, (Finset.mem_powersetCard.mp hT).2, hx⟩
  change (finiteUniformMeasure (Fin M → RowSlice N d)).real {x | ∃ T, T.card = ell ∧ x ∈ E T} ≤ _
  rw [hEventEq]
  calc
    _ ≤ ∑ T ∈ S, (finiteUniformMeasure (Fin M → RowSlice N d)).real (E T) := measureReal_biUnion_finset_le S E
    _ ≤ ∑ T ∈ S, Real.exp U := Finset.sum_le_sum (fun T hT => hFixed T hT)
    _ = (Fintype.card ι |>.choose ell : ℝ) * Real.exp U := by
      simp only [Finset.sum_const, nsmul_eq_mul, S, Finset.card_powersetCard, Finset.card_univ]
    _ ≤ Real.exp ((ell : ℝ) * (1 + Real.log ((N : ℝ) / ell))) * Real.exp U :=
      mul_le_mul_of_nonneg_right (choose_le_ambient_log_entropy hCols hell hellCols) (Real.exp_pos U).le
    _ = Real.exp ((ell : ℝ) * (1 + Real.log ((N : ℝ) / ell)) + U) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-3 * Real.log (N : ℝ) - 2 * d * ell) := by
      apply Real.exp_le_exp.mpr
      dsimp [U]
      linarith [column_degree_entropy_exponent_le hell (hellCols.trans hCols) hd]
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; congr 1; congr 1; ring

theorem visible_degree_failure
    {ι : Type*} [Fintype ι]
    {M N d : ℕ} (a : ι ↪ Fin N) (hN : 0 < N) (hdN : d ≤ N)
    (hRows : M ≤ N) (hCols : Fintype.card ι ≤ N)
    (hd : 1 ≤ (d : ℝ)) :
    (finiteUniformMeasure (Fin M → RowSlice N d)).real {x |
      ¬ MatrixColumnDegreeBudget (visible a x) 8 N d} ≤ ((N : ℝ)⁻¹) ^ 3 := by
  let E := fun j : ℕ => {x : Fin M → RowSlice N d | ∃ T : Finset ι, T.card = j + 1 ∧
    8 * ((j + 1 : ℕ) : ℝ) * (d + Real.log ((N : ℝ) / (j + 1 : ℕ))) <
      ∑ k ∈ T, ((matrixColumnSupport (visible a x) k).card : ℝ)}
  have hSubset : {x : Fin M → RowSlice N d | ¬ MatrixColumnDegreeBudget (visible a x) 8 N d} ⊆
      ⋃ j ∈ Finset.range (Fintype.card ι), E j := by
    intro x hx
    obtain ⟨T, hFailure⟩ := not_forall.mp hx
    have hStrict := lt_of_not_ge hFailure
    have hCardPos : 0 < T.card := by
      by_contra hNot
      have hEmpty : T = ∅ := Finset.card_eq_zero.mp (by omega)
      simp only [hEmpty, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul,
        lt_self_iff_false] at hStrict
    have hCardUpper : T.card ≤ Fintype.card ι := Finset.card_le_univ T
    have hRange : T.card - 1 ∈ Finset.range (Fintype.card ι) := Finset.mem_range.mpr (by omega)
    refine Set.mem_iUnion.mpr ⟨T.card - 1, Set.mem_iUnion.mpr ⟨hRange, T, by omega, ?_⟩⟩
    have hRank : T.card - 1 + 1 = T.card := by omega
    change 8 * ((T.card - 1 + 1 : ℕ) : ℝ) * (d + Real.log ((N : ℝ) / (T.card - 1 + 1 : ℕ))) < _
    simpa only [hRank] using hStrict
  have hBound : (finiteUniformMeasure (Fin M → RowSlice N d)).real {x |
      ¬ MatrixColumnDegreeBudget (visible a x) 8 N d} ≤ Real.exp (-3 * Real.log (N : ℝ)) := by
    calc
      _ ≤ (finiteUniformMeasure (Fin M → RowSlice N d)).real (⋃ j ∈ Finset.range (Fintype.card ι), E j) :=
        measureReal_mono hSubset (measure_ne_top _ _)
      _ ≤ ∑ j ∈ Finset.range (Fintype.card ι), (finiteUniformMeasure (Fin M → RowSlice N d)).real (E j) :=
        measureReal_biUnion_finset_le _ E
      _ ≤ ∑ j ∈ Finset.range (Fintype.card ι),
          Real.exp (-3 * Real.log (N : ℝ)) * Real.exp (-2 * (d : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        exact visible_subset_failure a hN hdN hRows hCols (by omega)
          (by simpa only [Finset.mem_range] using hj) hd
      _ = Real.exp (-3 * Real.log (N : ℝ)) *
          (∑ j ∈ Finset.range (Fintype.card ι), Real.exp (-2 * (d : ℝ) * ((j + 1 : ℕ) : ℝ))) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (sum_positive_degree_exponentials_le_one hd (Fintype.card ι)) (Real.exp_pos _).le
  simpa only [exp_negative_three_log_eq_inv_cube hN] using hBound

end CircularLaw.Divergent
