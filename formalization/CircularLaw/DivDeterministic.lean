import CircularLaw.DivTrajectory
import CircularLaw.PrincipalSingularInterlacing

/-!
# Advancing from the parent scale with few failed pairs
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

def reserve (k : ℕ) := k / 32
def steps (k : ℕ) := 4*k - reserve k
def start (M k : ℕ) := M - 4*k

variable {n m r k : ℕ} {t a γ η L : ℝ}

theorem corner_le (Z : ℕ → ℕ → ℂ) (h : m ≤ n) {i : ℕ} (hi : i < m) :
    sv (corner Z m) i ≤ sv (corner Z n) i := by
  rw [sv_near _ hi, sv_near _ (hi.trans_le h)]
  exact principal_singular_value_le (corner Z n) (Fin.castLEEmb h)
    ⟨i,hi⟩ ⟨i,hi.trans_le h⟩ rfl

theorem rank_after (hn : 6*k ≤ n) (hk : 32 ≤ k) {b : ℕ} (hb : b ≤ reserve k)
    (h : min (start n k + steps k - reserve k)
      (start n k - 2*k + 2 * steps k) ≤ r + 2*b) :
    n-k/2 < r ∧ k + 4*(n-k/2) ≤ 4*r := by
  unfold steps start reserve at *
  omega

theorem deterministic (Z : ℕ → ℕ → ℂ) (hn : 6*k ≤ n) (hk : 32 ≤ k)
    (hη : 0 < η) (ha : 0 < a) (hγ : 0 < γ) (hle : γ ≤ L)
    (hI : (n : ℝ) * (η / a) ≤ k)
    (hCost : 4*(1 + 8*charge γ L) ≤ Real.log η - Real.log t)
    (hA : Above (corner Z (start n k)) (2*k) a)
    (hBad : badPairs Z (start n k) (steps k) (reserve k) γ η L ≤ reserve k) :
    Above (corner Z n) (k/2) t := by
  have h0 : Active (corner Z (start n k)) (start n k - 2*k) :=
    fun i hi => ha.trans_le (hA i hi)
  have hr : 0 < reserve k := by unfold reserve; omega
  obtain ⟨r,hrr,hActive,hDef,hRank⟩ :=
    trajectory Z (steps k) hr (Nat.sub_le _ _) hη hγ hle h0
  obtain ⟨hEnd,hBig⟩ := rank_after hn hk hBad hRank
  have hCharge := charge_one hγ hle
  have hD : deficit (corner Z (start n k)) (start n k - 2*k) η ≤ k := by
    refine (deficit_init hη ha hA).trans (le_trans ?_ hI)
    have hL : ((start n k - 2*k : ℕ) : ℝ) ≤ n := by
      exact_mod_cast ((Nat.sub_le _ _).trans (show start n k ≤ n from Nat.sub_le _ _))
    exact mul_le_mul_of_nonneg_right hL (by positivity)
  have hT : (steps k : ℝ) ≤ 4 * k := by exact_mod_cast (show steps k ≤ 4 * k from Nat.sub_le _ _)
  have hR : (k : ℝ) + 4 * ((n-k/2 : ℕ) : ℝ) ≤ 4 * r := by exact_mod_cast hBig
  have hc : deficit (corner Z (start n k + steps k)) r η ≤
      (k : ℝ) * (1 + 8 * charge γ L) := by
    linarith only [hDef, hD, mul_le_mul_of_nonneg_right hT (zero_le_one.trans hCharge)]
  have hEnd' : start n k + steps k - (k/2 - reserve k) = n-k/2 := by
    unfold start steps reserve
    omega
  have hl : Real.log t ≤ Real.log η := by linarith
  have hAbove : Above (corner Z (start n k + steps k)) (k/2 - reserve k) t := by
    apply deficit_result hη hActive hl hc
    · rwa [hEnd']
    rw [hEnd']
    have hnn : (0 : ℝ) ≤ r - ((n-k/2 : ℕ) : ℝ) := by
      exact sub_nonneg.mpr (by exact_mod_cast hEnd.le)
    linarith only [mul_le_mul_of_nonneg_left hCost hnn,
      mul_le_mul_of_nonneg_right hR (by linarith : 0 ≤ 1 + 8 * charge γ L)]
  intro i hi
  have hu : i < start n k + steps k - (k/2 - reserve k) := hEnd'.symm ▸ hi
  exact (hAbove i hu).trans (corner_le Z (by unfold start steps; omega) (by omega))

end Divergent

end CircularLaw
