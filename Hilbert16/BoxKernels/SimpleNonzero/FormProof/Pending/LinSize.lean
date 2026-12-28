import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.RealizedGap
import Hilbert16.BoxKernels.SimpleZero.FormProof.RootHyp
/-!
# Branch readings: `brLin_size`
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε} {ρ₁ ρ₂ M₁ C₁ : ℝ} {ω₀ : Space N.factor.ordinaryCount} {ζ₀ : ℝ}

namespace ZeroLinearization

variable (L : ZeroLinearization N.factor.field.value N.profiles.clockPower (complexify ω₀) ζ₀
  ρ₁ ρ₂ M₁ C₁)

/-
Proof sketch:
As the second half of `brPhys_size` (which does not use the time exponent): for `x ∈ L.brSupp`,
`W = complexify w ∈ baseBoxC` and `|z - rRoot w| < ε` (`realized_gap`; the other alternative
contradicts `|z - rRoot w| < ρ₂/2`), the root is real (`root_real`), so
`‖W last - L.root W‖ < ε < ρ₂`; then `|rLin w| ≤ ‖L.lin W‖ ≤ C₁ ‖W last - L.root W‖ ≤ C₁ ε`
(`Complex.abs_re_le_norm`, `lin_size`).
-/
/-- Realized linear states of the branch are below `C₁ ε`, for every time
exponent. -/
theorem brLin_size (F : TerminalAnalyticFrame) (hsimple : SimpleRootHyp F N)
    (hεR : ε ≤ N.factor.radius)
    (hε : 4 * C₁ * ε < ρ₂) (hε₁ : 2 * ε < ρ₁) (hC₁ : 1 ≤ C₁) :
    ∀ x ∈ L.brSupp,
      |L.rLin (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x))| ≤ C₁ * ε := by
  intro x hx
  change x ∈ P.region ∧
    boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) ∈ L.tube (3 * ρ₁ / 4) at hx
  rcases hx with ⟨hxreg, htube⟩
  let p : Space a := fun i => x (Fin.castAdd 2 i)
  let w : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
    boxArg N p (P.coordinate x)
  have hρ₁ : 0 < ρ₁ := by
    have hnonneg : 0 ≤ ‖argOrd w - ω₀‖ := norm_nonneg _
    have hbound : ‖argOrd w - ω₀‖ < 3 * ρ₁ / 4 := by
      simpa [w, ZeroLinearization.tube] using htube.1
    linarith
  have hρ₂ : 0 < ρ₂ := by
    have hnonneg : 0 ≤ |w (Fin.last _) - L.rRoot w| := abs_nonneg _
    have hbound : |w (Fin.last _) - L.rRoot w| < ρ₂ / 2 := by
      simpa [ZeroLinearization.tube] using htube.2.2
    linarith
  have hωArg : ‖argOrd w - ω₀‖ < ρ₁ := by
    have hbound : ‖argOrd w - ω₀‖ < 3 * ρ₁ / 4 := by
      simpa [w, ZeroLinearization.tube] using htube.1
    nlinarith [hbound, hρ₁]
  have hargOrd : argOrd w = N.factor.ordinary p := by
    simpa [w] using (boxArg_ord p (P.coordinate x))
  have hω : ‖N.factor.ordinary p - ω₀‖ < ρ₁ := by
    rw [← hargOrd]
    exact hωArg
  have hprof : ‖argProf w‖ < ρ₁ := by
    have hbound : ‖argProf w‖ < profRad ρ₁ ρ₂ C₁ := by
      simpa [ZeroLinearization.tube] using htube.2.1
    have hrad : profRad ρ₁ ρ₂ C₁ ≤ ρ₁ / 2 := min_le_left _ _
    linarith
  have hW : complexify w ∈ baseBoxC (complexify ω₀) ρ₁ :=
    complexify_mem_baseBoxC hωArg hprof
  have hgap := L.realized_gap F hsimple hεR hε hε₁ hC₁ hxreg hω
  have hnear : |(P.coordinate x).2 - L.rRoot w| < ε := by
    rcases hgap with hnear | hfar
    · simpa [w, p] using hnear
    · exfalso
      have htubeState : |(P.coordinate x).2 - L.rRoot w| < ρ₂ / 2 := by
        have hstate : |w (Fin.last _) - L.rRoot w| < ρ₂ / 2 := htube.2.2
        simpa [w, boxArg_last] using hstate
      linarith
  have hεpos : 0 < ε := lt_of_le_of_lt (abs_nonneg _) hnear
  have hεltρ₂ : ε < ρ₂ := by
    have hmul : ε ≤ C₁ * ε := by
      simpa using (mul_le_mul_of_nonneg_right hC₁ hεpos.le)
    nlinarith [hε, hmul]
  have hrootReal : L.root (complexify w) = (L.rRoot w : ℂ) := by
    apply Complex.ext
    · rfl
    · exact L.root_real w hW
  have hlast : complexify w (Fin.last _) = ((P.coordinate x).2 : ℂ) := by
    simp [w, boxArg_last, complexify]
  have hdist : ‖complexify w (Fin.last _) - L.root (complexify w)‖ =
      |(P.coordinate x).2 - L.rRoot w| := by
    rw [hlast, hrootReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hdist_lt : ‖complexify w (Fin.last _) - L.root (complexify w)‖ < ρ₂ := by
    rw [hdist]
    exact hnear.trans hεltρ₂
  have hlin : ‖L.lin (complexify w)‖ ≤
      C₁ * ‖complexify w (Fin.last _) - L.root (complexify w)‖ :=
    L.lin_size (complexify w) hW hdist_lt
  have hreal : |L.rLin w| ≤ ‖L.lin (complexify w)‖ := by
    simpa [ZeroLinearization.rLin] using Complex.abs_re_le_norm (L.lin (complexify w))
  calc
    |L.rLin w| ≤ ‖L.lin (complexify w)‖ := hreal
    _ ≤ C₁ * ‖complexify w (Fin.last _) - L.root (complexify w)‖ := hlin
    _ ≤ C₁ * ε := by
      rw [hdist]
      exact mul_le_mul_of_nonneg_left hnear.le (le_of_lt (by linarith [hC₁]))

end ZeroLinearization

end Hilbert16.BoxKernels
