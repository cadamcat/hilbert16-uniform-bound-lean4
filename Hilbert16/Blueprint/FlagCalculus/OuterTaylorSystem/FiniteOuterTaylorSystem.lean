import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOwningCoefficientField
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `FiniteOuterTaylorSystem`

One declaration of `Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- The regular formal equation is made from the actual tensors. Its
pointwise inverse Jacobian is bounded on the original outer source room.
Outside that room the function-ring maps may be extended independently;
all claimed identities are on the genuine source room.
Source: 04-calculus.tex:1020–1048. -/
structure FiniteOuterTaylorSystem {sign : Bool} {band : Fin m}
    (C : FiniteOwningCoefficientField P sign band) where
  equation : PositiveImplicitEquation (finiteOwningSeeds C.terms C.positive)
    (ComplexSpace (n + k) → ℂ) q
  actual_tensors : ∀ a : ℝ, ∀ h
    (v : Fin h → Fin q → ComplexSpace (n + k) → ℂ) i y, y ∈ C.outer.sourceDomain →
      equation.coefficient (owningExponent a) h v i y =
        outerTaylorTensor (C.coefficient a) C.outerRoot.value h v i y
  inverse_bound : ∀ v : Fin q → ComplexSpace (n + k) → ℂ,
    ∀ y ∈ C.outer.sourceDomain,
      ‖fun i => (equation.jacobian.symm v) i y‖ ≤
        2 * ‖C.outer.linearization.symm.toContinuousLinearMap‖ * ‖fun i => v i y‖
