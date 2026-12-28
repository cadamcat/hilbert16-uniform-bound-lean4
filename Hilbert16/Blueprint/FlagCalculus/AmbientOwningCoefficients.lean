import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.ImplicitEvaluation
import Hilbert16.Blueprint.FlagCalculus.ImplicitFactory
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.Correction
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOuterTaylorSystem
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOwningCoefficientField
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningFormalCorrection
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningRootExpansion
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.Sum
import Hilbert16.Blueprint.FlagCalculus.OwningTruncations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.Retest.FormalArray
/-!
# Ambient outer coefficients before substitution of the root

The outer coefficient functions are constructed by finite recursion while
the old unknown input remains independent. Their exact evaluation on the
outer root feeds the existing current-symbol approximation interface.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- The regular ambient Taylor equation uses actual unknown derivatives
at an independent outer state. Only the ordinary constant is set to zero:
the ordinary linear term is the actual invertible complex derivative.
Pointwise comparison with the outer-root Taylor equation is required only
on its genuine source room.

Constructing this record needs the finite raw room and its complex unit.
No coefficient is defined by extending an already evaluated solution
constantly in the unknown state.
Source: 04-calculus.tex:1012–1048,1080–1087. -/
structure AmbientOuterTaylorSystem {sign : Bool} {band : Fin m}
    {C : FiniteOwningCoefficientField P sign band} (J : FiniteOuterTaylorSystem C) where
  equation : PositiveImplicitEquation (finiteOwningSeeds C.terms C.positive)
    ((ComplexSpace (n + k) × ComplexSpace q) → ℂ) q
  actual_tensors : ∀ a : ℝ, ∀ h
    (v : Fin h → Fin q → (ComplexSpace (n + k) × ComplexSpace q) → ℂ) i y x,
    (y, x) ∈ C.outer.tube →
      equation.coefficient (owningExponent a) h v i (y, x) =
        if a = 0 ∧ h = 0 then 0 else
          ∑ color : Fin h → Fin q,
            ((1 / (h.factorial : ℂ)) * unknownWirtingerJet (List.ofFn color)
              (fun u => C.coefficient a (y, u) i) x) * ∏ t, v t (color t) (y, x)
  comparison : ∀ y ∈ C.outer.sourceDomain,
    ImplicitEquationComparison (implicitPointEvaluation (y, C.outerRoot.value y))
      (implicitPointEvaluation y) equation J.equation

/-- The actual coefficient formula retains the independent outer state
through the entire finite recurrence. -/
def AmbientOuterTaylorSystem.coefficient {sign : Bool} {band : Fin m}
    {C : FiniteOwningCoefficientField P sign band} {J : FiniteOuterTaylorSystem C}
    (A : AmbientOuterTaylorSystem J) (a : ℝ) :
    (ComplexSpace (n + k) × ComplexSpace q) → ComplexSpace q :=
  ambientOwningCoefficient A.equation a

/-- Restriction to the actual outer root agrees with the previously
constructed function-ring correction on its genuine source domain. -/
theorem AmbientOuterTaylorSystem.coefficient_on_root {sign : Bool} {band : Fin m}
    {C : FiniteOwningCoefficientField P sign band} {J : FiniteOuterTaylorSystem C}
    (A : AmbientOuterTaylorSystem J) (a : ℝ) (y : ComplexSpace (n + k))
    (hy : y ∈ C.outer.sourceDomain) (i : Fin q) :
    A.coefficient a (y, C.outerRoot.value y) i =
      J.correction.solution.correction.coeff (owningExponent a) i y := by
  exact congrFun (ambientOwningCoefficient_at_root A.equation J.equation y
    (C.outerRoot.value y) (A.comparison y hy) a) i

/-- These actual ambient formulas supply the exact coefficient-identity
field of the current-inner-symbol expansion. No numerical residual or
asymptotic approximation is assumed or concluded here.
Source: 04-calculus.tex:1033–1062. -/
def AmbientOuterTaylorSystem.expansion {sign : Bool} {band : Fin m}
    {C : FiniteOwningCoefficientField P sign band} {J : FiniteOuterTaylorSystem C}
    (A : AmbientOuterTaylorSystem J) {N : ℕ} {E : ComplexTubeEquation (n + k) q}
    {T : ComplexTubeTrial E N} (B : ComplexTubeRoot T)
    (source : E.sourceDomain ⊆ C.outer.sourceDomain)
    (terms : Finset ℝ) (positive : ∀ a ∈ terms, 0 < a)
    (rate : (ComplexSpace (n + k) × ComplexSpace q) → ℂ) :
    OwningRootExpansion B C.outerRoot where
  formal := J.correction
  terms := terms
  positive := positive
  rate := rate
  coefficient := A.coefficient
  coefficient_identity := fun a _ y hy i => (A.coefficient_on_root a y (source hy) i).symm

/-- The resulting finite sum uses the original inner-root rate and the
independently constructed coefficients at the actual outer root. -/
theorem AmbientOuterTaylorSystem.expansion_sum {sign : Bool} {band : Fin m}
    {C : FiniteOwningCoefficientField P sign band} {J : FiniteOuterTaylorSystem C}
    (A : AmbientOuterTaylorSystem J) {N : ℕ} {E : ComplexTubeEquation (n + k) q}
    {T : ComplexTubeTrial E N} (B : ComplexTubeRoot T)
    (source : E.sourceDomain ⊆ C.outer.sourceDomain)
    (terms : Finset ℝ) (positive : ∀ a ∈ terms, 0 < a)
    (rate : (ComplexSpace (n + k) × ComplexSpace q) → ℂ)
    (y : ComplexSpace (n + k)) (i : Fin q) :
    (A.expansion B source terms positive rate).sum y i =
      ∑ a ∈ terms, Complex.exp (-(a : ℂ) * rate (y, B.value y)) *
        ambientOwningCoefficient A.equation a (y, C.outerRoot.value y) i := rfl

#print axioms AmbientOuterTaylorSystem.coefficient
#print axioms AmbientOuterTaylorSystem.coefficient_on_root
#print axioms AmbientOuterTaylorSystem.expansion
#print axioms AmbientOuterTaylorSystem.expansion_sum

end Hilbert16.Blueprint
