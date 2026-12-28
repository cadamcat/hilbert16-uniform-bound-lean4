import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.DriftConstants
import Hilbert16.PowerAnnuli.Additive.Pending.DriftBound
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Residual path: `residual_drift`

The constants are those of DriftConstants.lean; the bound is
`residual_drift_bound`.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

/-- On an actual residual path with large weights the residual stays below a
fixed multiple of the tolerance. Source: 10-terminal.tex:96-130, 486-495. -/
theorem residual_drift (F : TerminalAnalyticFrame) :
    ∃ Cw Kz η₀ : ℝ, 0 < Cw ∧ 0 < Kz ∧ 0 < η₀ ∧
      ∀ {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
        (N : AnnulusData P ε), N.FitsFrame F → N.clockPower = 1 → N.statePower = 1 →
        0 < ε → ε ≤ η₀ →
        ∀ {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ} (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)
          {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ},
          ResidualPath Rd V curve start finish →
          (∀ s ∈ Icc start finish, Cw ≤ weightAt N V (curve s)) →
          ∀ s₀ ∈ Icc start finish, ∀ s ∈ Icc start finish, |Rd.zAt V curve s₀ s| ≤ Kz * ε := by
  refine ⟨frameCw F, frameKz F, frameEta0 F, frameCw_pos F, frameKz_pos F, frameEta0_pos F, ?_⟩
  intro d a A P ε N hfit hc hm hε0 hεη ω₀ ρ₁ ρ₃ M C Rd V curve start finish hpath hweight s₀ hs₀ s hs
  exact residual_drift_bound F N hfit hc hm hε0 hεη Rd hpath hweight s₀ hs₀ s hs

end Hilbert16.PowerAnnuli
