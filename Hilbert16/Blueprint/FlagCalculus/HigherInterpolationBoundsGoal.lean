import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.Systems
/-! # Uniform higher-order bounds for the same finite interpolants -/

noncomputable section

namespace Hilbert16.Blueprint

/-- A later finite request has a common derivative bound on the original
full strip, for the SAME interpolants. Its constant precedes all anchors,
targets, bump scales and chosen interpolation coefficients. The original
finite coefficient and correction bounds suffice, even if coefficient zero
was chosen arbitrarily, because that coefficient is absent from the formula.
Source: 04-calculus.tex:751–786. -/
def HigherInterpolationBoundsStatement : Prop :=
  ∀ (n : ℕ) (b : Space n) (Q : OrdinaryInterpolationRequest n b) (c C : ℝ),
    0 < c → c ≤ 1 → 0 < C → c * Q.width ≤ Real.pi / 8 →
    ∀ N : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ (D : OrdinaryInterpolationDatum Q) (c₀ : ℝ), 0 < c₀ → c₀ ≤ c →
      ∀ I : LowerJetInterpolant Q D c c₀ C,
      ∀ a : ℕ, 0 < a → a ≤ N → ∀ (j : Fin n) (z : ℂ), z ∈ I.test.domain →
        ‖complexPathJet a (fun w => I.test.value w j) z‖ ≤
          K * interpolationAmplitude D c₀

end Hilbert16.Blueprint
