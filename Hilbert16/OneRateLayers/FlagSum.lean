import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Summable families of formal flag arrays and formal clock rates

A countable family of formal arrays is summable when the union of its supports
is successive-prefix left finite and every exponent lies in only finitely many
supports; its sum is then taken coefficientwise. The exponential of a clock
at a real rate is the shift monomial of the scaled affine formula times the
bounded factor of its ordinary part.

Source: `04-calculus.tex:1089–1144`; `08-mixed.tex:1138–1166`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

/-- A countable family of formal arrays whose supports have a successive-prefix
left finite union, every exponent meeting only finitely many members. -/
def FlagFamilySummable {m : ℕ} {R : Type*} [Zero R] (t : ℕ → CoefficientArray m R) : Prop :=
  PrefixLeftFinite (⋃ p, Function.support (t p).coeff) ∧
    ∀ ν, {p | (t p).coeff ν ≠ 0}.Finite

/-- The coefficientwise sum of a countable family of formal arrays. -/
def flagSum {m : ℕ} {R : Type*} [Ring R] (t : ℕ → CoefficientArray m R) : CoefficientArray m R :=
  arrayOfCoeff fun ν => ∑ᶠ p, (t p).coeff ν

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The ordinary part of a clock: the bounded remainder of a primary clock, or
the ordinary clock itself. -/
def clockOrdinary {D : RealFlagCoordinates F n b} {r : ℕ}
    {primary : Fin r → PrimaryCombination D} : ClockExpression D r primary → Space n → ℝ
  | .primary i => (primary i).ordinary.value
  | .ordinary v => v.value

/-- The coefficient vector of a clock in the flag scales (zero for an ordinary clock). -/
def clockCoefficient {D : RealFlagCoordinates F n b} {r : ℕ}
    {primary : Fin r → PrimaryCombination D} : ClockExpression D r primary → Space m
  | .primary i => (primary i).coefficient
  | .ordinary _ => 0

/-- The formal exponential `exp (-ρ q)` of a clock at the real rate `ρ`: the
shift monomial of `ρ` times the affine formula, with the bounded factor
`exp (-ρ o)` of the ordinary part. Source: `08-mixed.tex:12–24,1146–1150`. -/
def formalDecayRate (D : RealFlagCoordinates F n b) {r : ℕ}
    {primary : Fin r → PrimaryCombination D} (q : ClockExpression D r primary) (ρ : ℝ) :
    FlagArray m n b :=
  match q with
  | .primary i => flagMonomial m (ρ • (primary i).coefficient) *
      flagConstant m (fun t => (Real.exp (-(ρ * (primary i).ordinary.value t)) : ℂ))
  | .ordinary v => flagConstant m (fun t => (Real.exp (-(ρ * v.value t)) : ℂ))

end Hilbert16.OneRateLayers
