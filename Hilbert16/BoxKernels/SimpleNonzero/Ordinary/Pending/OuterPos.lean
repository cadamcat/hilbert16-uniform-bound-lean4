import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Path
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Path
import Hilbert16.Challenge
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/- Proof sketch. Put `q, p` (positive: `SimpleNonzeroForm.actionAt_pos`), `γ = gammaAt tq`. Unfold
`outerAt`: `Q - q = (p - q) + γ log (p / q)`. `0 ≤ log (p/q) ≤ p/q - 1 = (p - q)/q`
(`Real.log_nonneg`, `Real.log_le_sub_one_of_pos`), so `|γ log (p/q)| ≤ |γ/q| (p - q) < p - q`
(`hδ`), hence `Q - q > 0`. -/
/-- The outer value of a passage exceeds its inner action. -/
theorem outerAt_sub_pos (Fm : SimpleNonzeroForm N) (V : PolynomialVectorField)
    (curve : ℝ → Plane) {tq tp : ℝ}
    (hq : Fin.append (A.parameter V) (planeCoordinates (curve tq)) ∈ Fm.supp)
    (hp : Fin.append (A.parameter V) (planeCoordinates (curve tp)) ∈ Fm.supp)
    (hlt : Fm.actionAt V curve tq < Fm.actionAt V curve tp)
    (hδ : |Fm.gammaAt V curve tq / Fm.actionAt V curve tq| < 1) :
    0 < Fm.outerAt V curve tq tp - Fm.actionAt V curve tq := by
  unfold SimpleNonzeroForm.outerAt
  have hq0 : 0 < Fm.actionAt V curve tq := Fm.actionAt_pos V curve hq
  have hp0 : 0 < Fm.actionAt V curve tp := Fm.actionAt_pos V curve hp
  set q := Fm.actionAt V curve tq
  set p := Fm.actionAt V curve tp
  set γ := Fm.gammaAt V curve tq
  have hratio_pos : 0 < p / q := div_pos hp0 hq0
  have hratio_ge : 1 ≤ p / q := by
    rw [le_div_iff₀ hq0]
    linarith
  have hlog_nonneg : 0 ≤ Real.log (p / q) := Real.log_nonneg hratio_ge
  have hlog_le : Real.log (p / q) ≤ (p - q) / q := by
    have hsub : p / q - 1 = (p - q) / q := by
      rw [← div_self hq0.ne', ← sub_div]
    linarith [Real.log_le_sub_one_of_pos hratio_pos]
  have hdiff : 0 < p - q := by linarith
  have hδ' : |γ| / q < 1 := by
    simpa [abs_div, abs_of_pos hq0] using hδ
  have hlogmul : |γ| * Real.log (p / q) ≤ |γ| * (p - q) / q := by
    calc
      |γ| * Real.log (p / q) ≤ |γ| * ((p - q) / q) :=
        mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)
      _ = |γ| * (p - q) / q := by rw [mul_div_assoc]
  have hsign : -(|γ| * Real.log (p / q)) ≤ γ * Real.log (p / q) := by
    simpa [abs_mul, abs_of_nonneg hlog_nonneg] using neg_abs_le (γ * Real.log (p / q))
  have hfac : (p - q) * (1 - |γ| / q) = (p - q) - |γ| * (p - q) / q := by
    rw [mul_sub, mul_one]
    congr 1
    rw [mul_div_assoc', mul_comm (p - q) |γ|]
  have hprod : 0 < (p - q) * (1 - |γ| / q) := by
    have h1 : 0 < 1 - |γ| / q := by linarith
    exact mul_pos hdiff h1
  calc
    0 < (p - q) * (1 - |γ| / q) := hprod
    _ = (p - q) - |γ| * (p - q) / q := hfac
    _ ≤ (p - q) - |γ| * Real.log (p / q) := by linarith
    _ ≤ (p - q) + γ * Real.log (p / q) := by linarith
    _ = p + γ * Real.log (p / q) - q := by ring

end Hilbert16.BoxKernels
