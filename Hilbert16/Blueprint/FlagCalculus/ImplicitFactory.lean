import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Retest.ImplicitReplay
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

end Hilbert16.Blueprint
