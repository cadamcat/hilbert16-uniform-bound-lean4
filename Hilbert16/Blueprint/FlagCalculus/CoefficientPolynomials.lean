import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOuterTaylorSystem
import Hilbert16.Blueprint.FlagCalculus.OwningTruncations
/-!
# Finite polynomial formulas for implicit outer coefficients

The variables name actual ambient Taylor tensors and entries of the actual
inverse Jacobian. Finite replay compiles each correction coefficient into
a polynomial before the independent outer state is restricted to a root.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- The actual old factors used by a finite coefficient calculation. -/
inductive OwningTaylorAtom (q : ℕ) where
  | inverse (row column : Fin q)
  | tensor (seed : ℝ) (degree : ℕ) (color : Fin degree → Fin q) (row : Fin q)

abbrev OwningCoefficientPolynomial (q : ℕ) := MvPolynomial (OwningTaylorAtom q) ℂ

variable {q : ℕ}

/-- One symbolic inverse-normalized nonlinear coefficient calculation.
Every sum and product is finite and uses its complete ordered fiber.
Source: 04-calculus.tex:1020–1048. -/
def owningPolynomialStep (S : PositiveImplicitSeeds 1) (G : ImplicitSeedGeometry S)
    (a : Retest.FlagExponent 1 → Fin q → OwningCoefficientPolynomial q)
    (g : Retest.FlagExponent 1) (i : Fin q) : OwningCoefficientPolynomial q := by
  classical
  exact ∑ v ∈ (finite_positiveImplicitFiber G g).toFinset,
    -(∑ j : Fin q, MvPolynomial.X (.inverse i j) *
      ∑ color : Fin v.2.length → Fin q,
        MvPolynomial.X (.tensor (ofLex v.1).1 v.2.length color j) *
          ∏ t, a (v.2.get t) (color t))

/-- The finite symbolic replay starts from zero, just as the constructed
actual correction. Its depth depends only on the positive seed support. -/
def owningPolynomialReplay (S : PositiveImplicitSeeds 1) :
    ℕ → Retest.FlagExponent 1 → Fin q → OwningCoefficientPolynomial q
  | 0 => 0
  | d + 1 => owningPolynomialStep S (implicitSeedGeometry S) (owningPolynomialReplay S d)

/-- A coefficient has one actual finite polynomial formula. -/
def owningCoefficientPolynomial (S : PositiveImplicitSeeds 1)
    (g : Retest.FlagExponent 1) (i : Fin q) : OwningCoefficientPolynomial q :=
  owningPolynomialReplay S (Retest.implicitReplayDepth S.prefixLeftFinite S.positive g) g i

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {sign : Bool} {band : Fin m} {C : FiniteOwningCoefficientField P sign band}
  {J : FiniteOuterTaylorSystem C}

end Hilbert16.Blueprint
