import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `RealImplicitFieldBounds`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RealImplicitJets`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {p q : ℕ}

/-- Finite bounds on the actual ambient equation over the full independent
unknown ball. No derivative of a pointwise error bound is assumed.
Source: 04-calculus.tex:683–687,943–967. -/
structure RealImplicitFieldBounds (P : RealRegularImplicitProblem p q) (d : ℕ) (M : ℝ) : Prop where
  derivative : ∀ a, 1 ≤ a → a ≤ d + 1 → ∀ y ∈ P.sourceDomain,
    ∀ x ∈ Metric.closedBall P.root P.radius,
      ‖iteratedFDeriv ℝ a P.equation (Fin.append y x)‖ ≤ M
