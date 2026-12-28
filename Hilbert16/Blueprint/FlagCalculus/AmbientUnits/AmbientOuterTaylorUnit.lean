import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOuterTaylorSystem
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOwningCoefficientField
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.OwningRoomsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `AmbientOuterTaylorUnit`

One declaration of `Hilbert16.Blueprint.FlagCalculus.AmbientUnits`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {sign : Bool} {band : Fin m} {C : FiniteOwningCoefficientField P sign band}
  {J : FiniteOuterTaylorSystem C}

/-- The actual ambient inverse is bounded and its finite tensor/inverse
atoms are smooth on the original common room. Analytic old coefficients
give analytic atoms there. The formal correction remains the previously
proved finite recursion.
Source: 04-calculus.tex:1033–1048,1080–1087. -/
structure AmbientOuterTaylorUnit (J : FiniteOuterTaylorSystem C) where
  ambient : AmbientOuterTaylorSystem J
  inverse_bound : ∀ v : Fin q → (ComplexSpace (n + k) × ComplexSpace q) → ℂ,
    ∀ z ∈ C.outer.tube,
      ‖fun i => (ambient.equation.jacobian.symm v) i z‖ ≤
        2 * ‖C.outer.linearization.symm.toContinuousLinearMap‖ * ‖fun i => v i z‖
  /-- Every finite derivative of the actual inverse and Taylor atoms.
  Source: 04-calculus.tex:101–109,1033–1048,1080–1087. -/
  smooth : ∀ atom, ContDiffOn ℝ (⊤ : ℕ∞) (ambient.atomValue atom) C.outer.tube
  analytic : (∀ a ∈ insert 0 C.terms, AnalyticOnNhd ℂ (C.coefficient a) C.outer.tube) →
    ∀ atom, AnalyticOnNhd ℂ (ambient.atomValue atom) C.outer.tube
