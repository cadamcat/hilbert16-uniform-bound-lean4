import Mathlib.Algebra.BigOperators.Finprod
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# Formal flag extraction of flag-independent coefficients

Along a flag substitution a dependent node is the exact shift monomial of its
logarithm formula times its bounded background factor, and a primary clock is
an explicit combination of such nodes plus a bounded ordinary input. The layer
exponential of a primary clock is a single shift monomial times a bounded
factor. A formal triple series in three strictly positive arrays is summed
coefficientwise; positivity makes each coefficient a finite sum and keeps the
support successive-prefix left finite.

Source: `07-regular.tex:436–447,459–503`; `02-flags.tex:25–49`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

/-- Formal arrays of complex ordinary germs at the limiting ordinary point. -/
abbrev FlagArray (m n : ℕ) (b : Space n) := CoefficientArray m (ComplexOrdinaryGerm b)

/-- An ordinary function placed at exponent zero. -/
def flagConstant (m : ℕ) {n : ℕ} {b : Space n} (g : Space n → ℂ) : FlagArray m n b :=
  CoefficientArray.constantHom m _ (ordinaryGermAt b g)

/-- The shift monomial `exp (-∑ ν_j Z_j)`. -/
def flagMonomial (m : ℕ) {n : ℕ} {b : Space n} (ν : Space m) : FlagArray m n b :=
  CoefficientArray.monomial (exponentOfCoordinates m ν)

/-- An array whose coefficient function is `f` when its support is successive-prefix
left finite (zero otherwise). -/
def arrayOfCoeff {m : ℕ} {R : Type*} [Ring R] (f : FlagExponent m → R) :
    CoefficientArray m R := by
  classical
  exact if h : PrefixLeftFinite (Function.support f) then ⟨f, h⟩ else 0

/-- Every exponent in the support is strictly positive. -/
def ArrayPositive {m : ℕ} {R : Type*} [Zero R] (a : CoefficientArray m R) : Prop :=
  ∀ ν ∈ Function.support a.coeff, 0 < ν

/-- The formal triple series `∑ c(a, l, j) ζ^a Q^l y^j`, summed coefficientwise. -/
def tripleSubstitution {m : ℕ} {R : Type*} [CommRing R] (c : ℕ → ℕ → ℕ → R)
    (ζ Q y : CoefficientArray m R) : CoefficientArray m R :=
  arrayOfCoeff fun ν => ∑ᶠ p : ℕ × ℕ × ℕ, c p.1 p.2.1 p.2.2 * (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The formal flag scale of a dependent node: `Z_i = exp (∑_j F_ij Z_j + β_i)` is the
shift monomial with exponent `-F_i` times the background factor `exp β_i`.
Source: `02-flags.tex:25–49`. -/
def formalScale (D : RealFlagCoordinates F n b) (i : Fin m) : FlagArray m n b :=
  flagMonomial m (-(F.coefficient i)) *
    flagConstant m (fun t => (Real.exp (D.background t i) : ℂ))

/-- The formal clock: a primary clock is `∑ c_i Z_i + o`, an ordinary clock its germ.
Source: `07-regular.tex:436–447`. -/
def formalClock (D : RealFlagCoordinates F n b) {r : ℕ} {primary : Fin r → PrimaryCombination D} :
    ClockExpression D r primary → FlagArray m n b
  | .primary i => (∑ j, flagConstant m (fun _ => ((primary i).coefficient j : ℂ)) * formalScale D j) +
      flagConstant m (fun t => ((primary i).ordinary.value t : ℂ))
  | .ordinary v => flagConstant m (fun t => (v.value t : ℂ))

/-- The formal layer exponential `exp (-q)`: the affine flag shift of a primary clock with
its bounded factor `exp (-o)`. Source: `07-regular.tex:455–457`. -/
def formalDecay (D : RealFlagCoordinates F n b) {r : ℕ} {primary : Fin r → PrimaryCombination D} :
    ClockExpression D r primary → FlagArray m n b
  | .primary i => flagMonomial m (primary i).coefficient *
      flagConstant m (fun t => (Real.exp (-(primary i).ordinary.value t) : ℂ))
  | .ordinary v => flagConstant m (fun t => (Real.exp (-v.value t) : ℂ))

end Hilbert16.OneRateLayers
