import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningFormalCorrection
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.ImplicitCorrection
import Hilbert16.Retest.ImplicitFiber
import Hilbert16.Retest.ImplicitReplay
import Hilbert16.Retest.IncrementAlphabet
import Hilbert16.Retest.PrefixSupport
/-!
# Constructing the positive implicit recursion interface

The nonlinear Taylor fibers agree with the finite implicit coefficient
fibers. Their well-founded correction and support-dependent finite replay
therefore supply the implicit factory for actual multilinear equations.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

universe u

variable {m q : ℕ} {S : PositiveImplicitSeeds m} {R : Type u} [CommRing R]

/-- The implicit support is exactly the nonzero additive closure used by
the finite coefficient construction. Source: 04-calculus.tex:1038–1048. -/
theorem implicitPositiveClosure_eq (S : PositiveImplicitSeeds m) :
    implicitPositiveClosure S = Retest.positiveClosureAlphabet S.support := by
  rfl

/-- Positive prefix-left-finite seeds supply the entire support geometry;
no coefficient values enter its construction.
Source: 04-calculus.tex:1038–1048. -/
theorem implicitSeedGeometry (S : PositiveImplicitSeeds m) : ImplicitSeedGeometry S where
  prefixLeftFinite := S.prefixLeftFinite.positiveClosureAlphabet S.positive
  positive := Retest.positiveClosureAlphabet_positive S.positive

/-- The Taylor fiber omits precisely the ordinary constant and ordinary
linear terms already separated by the regular Jacobian.
Source: 04-calculus.tex:1020–1048. -/
theorem positiveImplicitFiber_eq (S : PositiveImplicitSeeds m) (g : Retest.FlagExponent m) :
    positiveImplicitFiber S g = Retest.implicitCoefficientFiber S.support g := by
  rfl

/-- The actual inverse Jacobian normalizes every multilinear Taylor term.
Source: 04-calculus.tex:1038–1048. -/
def PositiveImplicitEquation.normalizedWeight (E : PositiveImplicitEquation S R q)
    (seed : Retest.FlagExponent m) (degree : ℕ)
    (v : Fin degree → Fin q → R) : Fin q → R :=
  -E.jacobian.symm (E.coefficient seed degree v)

/-- Both interfaces perform the same finite coefficient sum, with the
same ordered correction words and inverse Jacobian.
Source: 04-calculus.tex:1038–1048. -/
theorem implicitCoefficientStep_eq (E : PositiveImplicitEquation S R q)
    (H : ImplicitSeedGeometry S) (a : Retest.FlagExponent m → Fin q → R)
    (g : Retest.FlagExponent m) :
    implicitCoefficientStep E H a g = Retest.implicitCoefficientFunctional
      S.prefixLeftFinite S.positive E.normalizedWeight a g := by
  rfl

/-- Finite replay in the two interfaces consists of identical updates,
including at arbitrary initial coefficient functions.
Source: 04-calculus.tex:1038–1048. -/
theorem implicitCoefficientReplay_eq (E : PositiveImplicitEquation S R q)
    (H : ImplicitSeedGeometry S) (initial : Retest.FlagExponent m → Fin q → R)
    (d : ℕ) :
    implicitCoefficientReplay E H initial d = Retest.implicitReplay
      S.prefixLeftFinite S.positive E.normalizedWeight initial d := by
  induction d with
  | zero => rfl
  | succ d ih =>
      funext g
      simp only [implicitCoefficientReplay, Retest.implicitReplay, ih,
        implicitCoefficientStep_eq]

/-- The proved finite correction construction supplies the actual
multilinear equation's unique array and its support-dependent replay bound.
Source: 04-calculus.tex:1033–1048. -/
def positiveImplicitSolution (E : PositiveImplicitEquation S R q) :
    PositiveImplicitSolution E (implicitSeedGeometry S)
      (Retest.implicitReplayDepth S.prefixLeftFinite S.positive) where
  correction := Retest.implicitCorrection S.prefixLeftFinite S.positive E.normalizedWeight
  supported := Retest.support_implicitCorrectionCoeff_subset
    S.prefixLeftFinite S.positive E.normalizedWeight
  recursion := fun g => (Retest.implicitCorrection_coeff_eq
    S.prefixLeftFinite S.positive E.normalizedWeight g).trans
      (implicitCoefficientStep_eq E (implicitSeedGeometry S) _ g).symm
  unique := by
    intro a ha
    apply Retest.implicitCorrection_unique S.prefixLeftFinite S.positive E.normalizedWeight
    intro g
    exact (ha g).trans (implicitCoefficientStep_eq E (implicitSeedGeometry S) _ g)
  replay := by
    intro initial g d hd
    rw [implicitCoefficientReplay_eq]
    exact Retest.implicitReplay_eq_correction
      S.prefixLeftFinite S.positive E.normalizedWeight initial g d hd

/-- Every previously supplied solution has exactly the constructed array,
even when it carries different support proofs or replay depths.
Source: 04-calculus.tex:1038–1048,1080–1095. -/
theorem PositiveImplicitSolution.eq_constructedCorrection
    {E : PositiveImplicitEquation S R q} {H : ImplicitSeedGeometry S}
    {depth : Retest.FlagExponent m → ℕ} (A : PositiveImplicitSolution E H depth) :
    A.correction = (positiveImplicitSolution E).correction :=
  A.same_correction (positiveImplicitSolution E)

/-- The support and replay depth are fixed before every coefficient ring,
dimension and actual Taylor equation. This constructs the factory without
an additional implicit-algebra hypothesis.
Source: 04-calculus.tex:1038–1048. -/
def positiveImplicitRecursionFactory (S : PositiveImplicitSeeds m) :
    PositiveImplicitRecursionFactory.{u} S where
  geometry := implicitSeedGeometry S
  depth := Retest.implicitReplayDepth S.prefixLeftFinite S.positive
  construct := fun _ _ _ E => ⟨positiveImplicitSolution E⟩

/-- Positive seed data always admit the required finite recursion factory.
Source: 04-calculus.tex:1038–1048. -/
theorem positive_implicit_recursion_factory (S : PositiveImplicitSeeds m) :
    Nonempty (PositiveImplicitRecursionFactory.{u} S) :=
  ⟨positiveImplicitRecursionFactory S⟩

/-- The current-symbol correction is constructed directly from its actual
tail coefficient functions and multilinear equation. Its factory and
solution need no independently supplied existence certificate.
Source: 04-calculus.tex:1033–1048. -/
def owningFormalCorrection {p q : ℕ} (S : PositiveImplicitSeeds 1)
    (E : PositiveImplicitEquation S (ComplexSpace p → ℂ) q) :
    OwningFormalCorrection p q where
  seeds := S
  factory := positiveImplicitRecursionFactory S
  equation := E
  solution := positiveImplicitSolution E

#print axioms implicitPositiveClosure_eq
#print axioms implicitSeedGeometry
#print axioms positiveImplicitFiber_eq
#print axioms PositiveImplicitEquation.normalizedWeight
#print axioms implicitCoefficientStep_eq
#print axioms implicitCoefficientReplay_eq
#print axioms positiveImplicitSolution
#print axioms PositiveImplicitSolution.eq_constructedCorrection
#print axioms positiveImplicitRecursionFactory
#print axioms positive_implicit_recursion_factory
#print axioms owningFormalCorrection

end Hilbert16.Blueprint
