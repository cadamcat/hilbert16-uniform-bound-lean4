import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `RealImplicitDerivativeControl`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RealImplicitJets`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {p q : ℕ}

/-- One constant controls the independent real branch derivatives and all
slow path families with the given finite equation bound. Constants precede
the family and its numerical vanishing modulus.
Source: 04-calculus.tex:683–687,943–967. -/
structure RealImplicitDerivativeControl {P : RealRegularImplicitProblem p q}
    (B : RealOrdinaryBranch P) (d : ℕ) (M : ℝ) where
  constant : ℝ
  constant_positive : 0 < constant
  independent : ∀ a, 1 ≤ a → a ≤ d → ∀ y ∈ P.sourceDomain,
    ‖iteratedFDeriv ℝ a B.value y‖ ≤ constant
  path : ∀ (ι : Type) (T : RealImplicitPathFamily P d M ι) i j a,
    0 < a → a ≤ d → ∀ u, T.start i < u →
      ‖realJet a (fun v => (B.value (T.path i v) j : ℂ)) u‖ ≤ constant * T.small.value u
