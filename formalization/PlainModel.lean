import Mathlib

/-!
# Review statements using only mathlib

These definitions and closed propositions were extracted from the Boolean
formulation. No project module is imported. The file Comparison.lean
supplies each proof directly by type conversion.
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace PlainModel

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

def count : Prop :=
  ∀ {n d : ℕ},
    Nat.card (Sample n d) = (n.choose d)^n

def positive_count : Prop :=
  ∀ {n d : ℕ} (_hd : d ≤ n),
    0 < Nat.card (Sample n d)

def sharp : Prop :=
  ∀ (d : ℕ → ℕ) (_valid : ∀ᶠ n in atTop, 0 < d n ∧ d n < n),
    converges d ↔ Tendsto d atTop atTop ∧ Tendsto (fun n => n - d n) atTop atTop

def shifted : Prop :=
  ∀ (d : ℕ → ℕ) (_hd : Tendsto d atTop atTop)
    (_hc : Tendsto (fun n => n - d n) atTop atTop)
    (z : ℂ) (_hz : z ≠ 0) (ε : ℝ) (_hε : 0 < ε),
    Tendsto (fun n => probability (n := n) (d := d n) (logFailure z ε)) atTop (𝓝 0)

def singular : Prop :=
  ∀ (d : ℕ → ℕ) (_hd : Tendsto d atTop atTop)
    (_h : Tendsto (fun n : ℕ => Real.log n - (d n : ℝ)) atTop atTop),
    converges d ∧ Tendsto (fun n => probability (n := n) (d := d n)
      (fun A => (raw A).det ≠ 0)) atTop (𝓝 0)

def sublinear_nullity : Prop :=
  ∀ (k : ℕ → ℕ) (_hk : ∀ᶠ n in atTop, 0 < k n)
    (_hs : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 0)),
    ∃ d : ℕ → ℕ, (∀ᶠ n in atTop, 0 < d n ∧ d n < n) ∧ Tendsto d atTop atTop ∧
      Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 0) ∧ converges d ∧
      Tendsto (fun n => probability (n := n) (d := d n)
        (fun A => k n ≤ Module.finrank ℂ (LinearMap.ker (raw A).toLin'))) atTop (𝓝 1)

def aggregate : Prop :=
  ∀ (d : ℕ → ℕ)
    (_h : Tendsto (fun n => min (d n) (n - d n)) atTop atTop)
    (z : ℂ) (_hz : z ≠ 0) (ε : ℝ) (_hε : 0 < ε),
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun n => probability (n := n) (d := d n)
      (fun A => (normalized A - z • 1).det = 0 ∨
        ∃ η : ℝ, |η| ≤ r ∧ ε < loss (normalized A - z • 1) η)) atTop (𝓝 0)

def sparse_loss : Prop :=
  ∀ (d : ℕ → ℕ) (_hd : Tendsto d atTop atTop)
    (_hs : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 0)) (z : ℂ) (_hz : z ≠ 0)
    (η : ℕ → ℝ) (_hη : Tendsto η atTop (𝓝 0)) (ε : ℝ) (_hε : 0 < ε),
    Tendsto (fun n => probability (n := n) (d := d n)
      (fun A => (byDegree A - z • 1).det = 0 ∨
        ε < loss (byDegree A - z • 1) (η n))) atTop (𝓝 0)

def sparse_loss_iff : Prop :=
  ∀ (d : ℕ → ℕ) (_hd : Tendsto d atTop atTop)
    (_hs : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 0)) (z : ℂ) (_hz : z ≠ 0)
    (η : ℕ → ℝ),
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => probability (n := n) (d := d n)
      (fun A => (byDegree A - z • 1).det = 0 ∨
        ε < loss (byDegree A - z • 1) (η n))) atTop (𝓝 0)) ↔
          Tendsto η atTop (𝓝 0)

def absolute : Prop :=
  ∀ (d : ℕ → ℕ)
    (_h : Tendsto (fun n => min (d n) (n - d n)) atTop atTop)
    (z : ℂ) (_hz : z ≠ 0) (ε : ℝ) (_hε : 0 < ε),
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      Tendsto (fun n => probability (n := n) (d := d n)
        (fun A =>
          let B := normalized A - z • 1
          B.det = 0 ∨ ε < (∑ j : Fin n,
            let s := Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues₀
              ⟨j.val,by simpa only [Fintype.card_fin] using j.isLt⟩)
            if T < |Real.log s| then |Real.log s| else 0) / n)) atTop (𝓝 0)

def sparse_aggregate : Prop :=
  ∀ (d : ℕ → ℕ)
    (_hd : Tendsto d atTop atTop)
    (_hs : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 0))
    (z : ℂ) (_hz : z ≠ 0) (ε : ℝ) (_hε : 0 < ε),
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun n => probability (n := n) (d := d n)
      (fun A => (byDegree A - z • 1).det = 0 ∨
        ∃ η : ℝ, |η| ≤ r ∧ ε < loss (byDegree A - z • 1) η)) atTop (𝓝 0)

def variance_loss_iff : Prop :=
  ∀ (d : ℕ → ℕ)
    (_h : Tendsto (fun n => min (d n) (n - d n)) atTop atTop)
    (z : ℂ) (_hz : z ≠ 0)
    (η : ℕ → ℝ),
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => probability (n := n) (d := d n)
      (fun A => (normalized A - z • 1).det = 0 ∨
        ε < loss (normalized A - z • 1) (η n))) atTop (𝓝 0)) ↔
          Tendsto η atTop (𝓝 0)

def sparse_absolute : Prop :=
  ∀ (d : ℕ → ℕ)
    (_hd : Tendsto d atTop atTop)
    (_hs : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 0))
    (z : ℂ) (_hz : z ≠ 0) (ε : ℝ) (_hε : 0 < ε),
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      Tendsto (fun n => probability (n := n) (d := d n)
        (fun A =>
          let B := byDegree A - z • 1
          B.det = 0 ∨ ε < (∑ j : Fin n,
            let s := Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues₀
              ⟨j.val,by simpa only [Fintype.card_fin] using j.isLt⟩)
            if T < |Real.log s| then |Real.log s| else 0) / n)) atTop (𝓝 0)

end PlainModel
