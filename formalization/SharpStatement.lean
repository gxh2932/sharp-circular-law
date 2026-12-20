import CircularLaw

/-!
# Direct counting formulation of the sharp circular law

The model, normalization, eigenvalue test, reference integral and probability
below are written using only Lean and mathlib objects. The bridge proves that
the project's support-based statement describes exactly this model. Compile
this file separately after building CircularLaw.
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace SharpStatement

/-- All Boolean matrices with exactly d ones in each row, including the diagonal. -/
abbrev Sample (n d : ℕ) :=
  {A : Matrix (Fin n) (Fin n) Bool // ∀ i, ∑ j, (A i j).toNat = d}

/-- Each Boolean matrix is counted once. -/
def probability {n d : ℕ} (E : Sample n d → Prop) : ℝ :=
  (Nat.card {A // E A} : ℝ) / (n.choose d : ℝ)^n

def raw {n d : ℕ} (A : Sample n d) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if A.val i j then 1 else 0

def normalized {n d : ℕ} (A : Sample n d) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (if A.val i j then (1 : ℂ) else 0) /
    (Real.sqrt ((d : ℝ) * ((n : ℝ) - d) / n) : ℂ)

/-- A witness to a bounded-Lipschitz deviation can depend on the sample. -/
def bad {n d : ℕ} (ε : ℝ) (A : Sample n d) : Prop :=
  ∃ f : ℂ → ℝ, (∀ z, |f z| ≤ 1) ∧ (∀ z w, |f z - f w| ≤ ‖z - w‖) ∧
    ε < |((normalized A).charpoly.roots.map f).sum / n -
      (∫ z in Metric.closedBall (0 : ℂ) 1, f z ∂volume) / Real.pi|

def converges (d : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => probability (n := n) (d := d n) (bad ε)) atTop (𝓝 0)

def diskPotential (z : ℂ) : ℝ :=
  if ‖z‖ ≤ 1 then (‖z‖ ^ 2 - 1) / 2 else Real.log ‖z‖

def logFailure {n d : ℕ} (z : ℂ) (ε : ℝ) (A : Sample n d) : Prop :=
  (normalized A - z • 1).det = 0 ∨
    ε < |Real.log ‖(normalized A - z • 1).det‖ / n - diskPotential z|

/-- The loss uses the literal eigenvalues of B B*, counted with multiplicity. -/
def loss {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (η : ℝ) : ℝ :=
  (∑ j : Fin n, Real.log (1 + η^2 /
    (Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues₀
      ⟨j.val,by simpa only [Fintype.card_fin] using j.isLt⟩)) / (2*(n : ℝ))

def byDegree {n d : ℕ} (A : Sample n d) : Matrix (Fin n) (Fin n) ℂ :=
  (Real.sqrt (d : ℝ) : ℂ)⁻¹ • raw A

section Bridge

open CircularLaw

variable {n d : ℕ}

def toSupports (A : Sample n d) : RowSliceMatrix n d := fun i =>
  ⟨Finset.univ.filter fun j => A.val i j, by
    rw [Finset.card_filter]
    refine Eq.trans ?_ (A.property i)
    apply Finset.sum_congr rfl
    intro j _
    cases A.val i j <;> simp⟩

def ofSupports (x : RowSliceMatrix n d) : Sample n d :=
  ⟨Matrix.of fun i j => decide (j ∈ (x i).val), fun i => by
    have he (j : Fin n) : (decide (j ∈ (x i).val)).toNat =
        if j ∈ (x i).val then 1 else 0 := by
      by_cases h : j ∈ (x i).val <;> simp [h]
    simp [he,(x i).property]⟩

def rows : Sample n d ≃ RowSliceMatrix n d where
  toFun := toSupports
  invFun := ofSupports
  left_inv A := by
    apply Subtype.ext
    ext i j
    simp [ofSupports, toSupports]
  right_inv x := by
    funext i
    apply Subtype.ext
    ext j
    simp [ofSupports, toSupports]

theorem count : Nat.card (Sample n d) = (n.choose d)^n := by
  rw [Nat.card_congr rows, Nat.card_eq_fintype_card, card_rowSliceMatrix]

theorem positive_count (hd : d ≤ n) : 0 < Nat.card (Sample n d) := by
  rw [count]
  exact pow_pos (Nat.choose_pos hd) _

theorem probability_eq (E : Sample n d → Prop) :
    probability E = uniformProbability (fun x => E (ofSupports x)) := by
  refine Eq.trans ?_ (uniformProbability_reindex rows.symm E).symm
  rw [probability,uniformProbability,count,Nat.cast_pow]

theorem normalized_eq (x : RowSliceMatrix n d) :
    normalized (ofSupports x) = normalizedMatrix x := by
  ext i j
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have he : (d : ℝ) * ((n : ℝ) - d) / n = bulkScaleSq n d := by
    unfold bulkScaleSq
    field_simp
  simp [normalized,ofSupports,normalizedMatrix,he,sliceMatrix,rowEntry,
    div_eq_mul_inv,mul_comm]

theorem nonsingular_iff (hd : 0 < d) (hv : d < n) (x : RowSliceMatrix n d) :
    (normalizedMatrix x).det ≠ 0 ↔ (raw (ofSupports x)).det ≠ 0 := by
  have hEq : raw (ofSupports x) = sliceMatrix x := by
    ext i j
    simp [raw,ofSupports,sliceMatrix,rowEntry]
  have hp := Real.sqrt_pos.mpr (bulkScaleSq_pos hd hv)
  have hc : (Real.sqrt (bulkScaleSq n d) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [hEq,normalizedMatrix,Matrix.det_smul]
  exact ⟨fun h h0 => h (by rw [h0,mul_zero]), fun h => mul_ne_zero (pow_ne_zero _ (inv_ne_zero hc)) h⟩

theorem diskIntegral (f : ℂ → ℝ) :
    (∫ z, f z ∂circularMeasure) =
      (∫ z in Metric.closedBall (0 : ℂ) 1, f z ∂volume) / Real.pi := by
  rw [circularMeasure,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.pi_pos.le,smul_eq_mul, inv_mul_eq_div]

theorem bad_iff {ε : ℝ} (hε : 0 < ε) (x : RowSliceMatrix n d) :
    bad ε (ofSupports x) ↔ ENNReal.ofReal ε <
      boundedLipschitzDistance (empiricalSpectralMeasure (normalizedMatrix x)) circularMeasure := by
  unfold bad boundedLipschitzDistance
  rw [normalized_eq,lt_iSup_iff]
  simp only [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le,empiricalSpectralMeasure_integral,
    diskIntegral]
  constructor
  · rintro ⟨f,hf,hl,h⟩
    have hLip : LipschitzWith 1 f := by
      apply LipschitzWith.of_dist_le_mul
      intro z w
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm_sub] using hl z w
    exact ⟨⟨f,hf,hLip⟩,h⟩
  · rintro ⟨⟨f,hf,hl⟩,h⟩
    refine ⟨f,hf,?_,h⟩
    intro z w
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm_sub] using hl.dist_le_mul z w

theorem converges_iff (d : ℕ → ℕ) : converges d ↔ CircularConvergence d := by
  have he (ε : ℝ) (hε : 0 < ε) :
      (fun n => probability (n := n) (d := d n) (bad ε)) = circularTail d ε := by
    funext n
    rw [probability_eq]
    simp only [circularTail, bad_iff hε]
  exact ⟨fun h ε hε => he ε hε ▸ h ε hε,
    fun h ε hε => (he ε hε).symm ▸ h ε hε⟩

theorem byDegree_eq (x : RowSliceMatrix n d) :
    byDegree (ofSupports x) = degreeNormalizedMatrix x := by
  have hEq : raw (ofSupports x) = sliceMatrix x := by
    ext i j
    simp [raw,ofSupports,sliceMatrix,rowEntry]
  rw [byDegree,hEq,degreeNormalizedMatrix]

theorem loss_eq (B : Matrix (Fin n) (Fin n) ℂ) (η : ℝ) :
    loss B η = regularizationLoss B η := by
  simp only [loss,regularizationLoss,orderedSquareSingularValues_sq]

end Bridge

/-- Sharp criterion expressed without project-specific probability or spectrum types. -/
theorem sharp (d : ℕ → ℕ) (valid : ∀ᶠ n in atTop, 0 < d n ∧ d n < n) :
    converges d ↔ Tendsto d atTop atTop ∧ Tendsto (fun n => n - d n) atTop atTop :=
  (converges_iff d).trans (CircularLaw.circular_law_iff_both d
    (valid.mono fun _ h => h.2.le))

/-- Direct count of exceptional shifted log determinants. -/
theorem shifted (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hc : Tendsto (fun n => n - d n) atTop atTop)
    (z : ℂ) (hz : z ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => probability (n := n) (d := d n) (logFailure z ε)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => min (d n) (n - d n)) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [hd.eventually_ge_atTop m, hc.eventually_ge_atTop m] with n h₁ h₂
    exact le_min h₁ h₂
  apply (CircularLaw.shifted_log_determinant_limit d hh z hz ε hε).congr'
  filter_upwards with n
  rw [probability_eq]
  simp only [logFailure,normalized_eq,diskPotential,CircularLaw.normalizedLogDeterminant,
    CircularLaw.circular_log_potential_formula]

/-- Below the logarithmic window, the raw, unscaled Boolean matrix is singular
with high probability even while the empirical measures converge. -/
theorem singular (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (h : Tendsto (fun n : ℕ => Real.log n - (d n : ℝ)) atTop atTop) :
    converges d ∧ Tendsto (fun n => probability (n := n) (d := d n)
      (fun A => (raw A).det ≠ 0)) atTop (𝓝 0) := by
  obtain ⟨hc,hs⟩ := CircularLaw.singular_circular_law d hd h
  refine ⟨(converges_iff d).mpr hc, hs.congr' ?_⟩
  filter_upwards [hd.eventually_gt_atTop 0,CircularLaw.Void.log_range h] with n hp hv
  rw [probability_eq]
  simp only [nonsingular_iff hp (by omega : d n < n)]

/-- Corollary 1.4 for the raw Boolean matrix, with the same degrees in both limits. -/
theorem sublinear_nullity (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 0 < k n)
    (hs : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 0)) :
    ∃ d : ℕ → ℕ, (∀ᶠ n in atTop, 0 < d n ∧ d n < n) ∧ Tendsto d atTop atTop ∧
      Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 0) ∧ converges d ∧
      Tendsto (fun n => probability (n := n) (d := d n)
        (fun A => k n ≤ Module.finrank ℂ (LinearMap.ker (raw A).toLin'))) atTop (𝓝 1) := by
  obtain ⟨d,hv,hd,hsp,hc,ht⟩ := CircularLaw.sublinear_nullity k hk hs
  refine ⟨d,hv,hd,hsp,(converges_iff d).mpr hc,ht.congr' ?_⟩
  filter_upwards with n
  rw [probability_eq]
  have he (x : CircularLaw.RowSliceMatrix n (d n)) :
      raw (ofSupports x) = CircularLaw.sliceMatrix x := by
    ext i j
    simp [raw,ofSupports,CircularLaw.sliceMatrix,CircularLaw.rowEntry]
  refine congrArg (CircularLaw.uniformProbability (α := CircularLaw.RowSliceMatrix n (d n))) ?_
  funext x
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ =>
    k n ≤ Module.finrank ℂ (LinearMap.ker M.toLin')) (he x).symm

/-- All-density formulation of the aggregate loss bound. -/
theorem aggregate (d : ℕ → ℕ)
    (h : Tendsto (fun n => min (d n) (n - d n)) atTop atTop)
    (z : ℂ) (hz : z ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun n => probability (n := n) (d := d n)
      (fun A => (normalized A - z • 1).det = 0 ∨
        ∃ η : ℝ, |η| ≤ r ∧ ε < loss (normalized A - z • 1) η)) atTop (𝓝 0) := by
  obtain ⟨r,hr,ht⟩ := CircularLaw.uniform_regularization_loss d h z hz ε hε
  refine ⟨r,hr,ht.congr' ?_⟩
  filter_upwards with n
  rw [probability_eq]
  simp only [normalized_eq,loss_eq]

/-- The sparse model with square-root-degree normalization. -/
theorem sparse_loss (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hs : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 0)) (z : ℂ) (hz : z ≠ 0)
    (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => probability (n := n) (d := d n)
      (fun A => (byDegree A - z • 1).det = 0 ∨
        ε < loss (byDegree A - z • 1) (η n))) atTop (𝓝 0) := by
  apply (CircularLaw.sparse_regularization_loss_limit d hd hs z hz η hη ε hε).congr'
  filter_upwards with n
  rw [probability_eq]
  simp only [byDegree_eq,loss_eq]

/-- Conversely, the loss cannot vanish along a nonvanishing sequence. -/
theorem sparse_loss_iff (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hs : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 0)) (z : ℂ) (hz : z ≠ 0)
    (η : ℕ → ℝ) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => probability (n := n) (d := d n)
      (fun A => (byDegree A - z • 1).det = 0 ∨
        ε < loss (byDegree A - z • 1) (η n))) atTop (𝓝 0)) ↔
          Tendsto η atTop (𝓝 0) := by
  refine ⟨fun h => (CircularLaw.sparse_regularization_loss_iff d hd hs z hz η).mp ?_,
    fun hη => sparse_loss d hd hs z hz η hη⟩
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards with n
  rw [probability_eq]
  simp only [byDegree_eq,loss_eq]

/-- The absolute log test in the variance normalization. -/
theorem absolute (d : ℕ → ℕ)
    (h : Tendsto (fun n => min (d n) (n - d n)) atTop atTop)
    (z : ℂ) (hz : z ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      Tendsto (fun n => probability (n := n) (d := d n)
        (fun A =>
          let B := normalized A - z • 1
          B.det = 0 ∨ ε < (∑ j : Fin n,
            let s := Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues₀
              ⟨j.val,by simpa only [Fintype.card_fin] using j.isLt⟩)
            if T < |Real.log s| then |Real.log s| else 0) / n)) atTop (𝓝 0) := by
  obtain ⟨t,ht,hl⟩ := CircularLaw.singular_log_uniform_integrability d h z hz ε hε
  refine ⟨t,ht,fun T hT => (hl T hT).congr' ?_⟩
  filter_upwards with n
  rw [probability_eq]
  simp only [normalized_eq,CircularLaw.LogLoss.absTail,CircularLaw.finiteMean,
    Fintype.card_fin,CircularLaw.orderedSquareSingularValues]


/-- Theorem 10.1, uniform interval with degree normalization. -/
theorem sparse_aggregate (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop)
    (hs : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 0))
    (z : ℂ) (hz : z ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun n => probability (n := n) (d := d n)
      (fun A => (byDegree A - z • 1).det = 0 ∨
        ∃ η : ℝ, |η| ≤ r ∧ ε < loss (byDegree A - z • 1) η)) atTop (𝓝 0) := by
  obtain ⟨r,hr,ht⟩ := CircularLaw.sparse_uniform_regularization_loss d hd hs z hz ε hε
  refine ⟨r,hr,ht.congr' ?_⟩
  filter_upwards with n
  rw [probability_eq]
  simp only [byDegree_eq,loss_eq]

/-- Theorem 10.1, necessity and sufficiency with variance normalization. -/
theorem variance_loss_iff (d : ℕ → ℕ)
    (h : Tendsto (fun n => min (d n) (n - d n)) atTop atTop)
    (z : ℂ) (hz : z ≠ 0)
    (η : ℕ → ℝ) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => probability (n := n) (d := d n)
      (fun A => (normalized A - z • 1).det = 0 ∨
        ε < loss (normalized A - z • 1) (η n))) atTop (𝓝 0)) ↔
          Tendsto η atTop (𝓝 0) := by
  simp only [probability_eq,normalized_eq,loss_eq]
  exact CircularLaw.regularization_loss_iff d h z hz η

/-- Theorem 10.1, absolute tail with degree normalization. -/
theorem sparse_absolute (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop)
    (hs : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 0))
    (z : ℂ) (hz : z ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      Tendsto (fun n => probability (n := n) (d := d n)
        (fun A =>
          let B := byDegree A - z • 1
          B.det = 0 ∨ ε < (∑ j : Fin n,
            let s := Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues₀
              ⟨j.val,by simpa only [Fintype.card_fin] using j.isLt⟩)
            if T < |Real.log s| then |Real.log s| else 0) / n)) atTop (𝓝 0) := by
  obtain ⟨t,ht,hl⟩ := CircularLaw.sparse_singular_log_uniform_integrability d hd hs z hz ε hε
  refine ⟨t,ht,fun T hT => (hl T hT).congr' ?_⟩
  filter_upwards with n
  rw [probability_eq]
  simp only [byDegree_eq,CircularLaw.LogLoss.absTail,CircularLaw.finiteMean,
    Fintype.card_fin,CircularLaw.orderedSquareSingularValues]

#print axioms count
#print axioms positive_count
#print axioms sharp
#print axioms shifted
#print axioms singular
#print axioms sublinear_nullity
#print axioms aggregate
#print axioms sparse_loss
#print axioms sparse_loss_iff
#print axioms absolute
#print axioms sparse_aggregate
#print axioms variance_loss_iff
#print axioms sparse_absolute
end SharpStatement
