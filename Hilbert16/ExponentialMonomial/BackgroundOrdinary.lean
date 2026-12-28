import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.PacketCalculus.LocalIncrementAlgebra
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Ordinary representatives of a positive background increment

The owning part of a background series keeps the original coefficient on a
strictly positive local exponent and is zero elsewhere. The background atlas
already supplies the holomorphic representative of every full exponent.
Source: 04-calculus.tex:141–158,315–329.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest
open Set

variable {m n : ℕ} {b : Space n}

/-- The zero function represents the zero germ. -/
def ordinaryZero : OrdinaryCoefficient n b 0 where
  domain := Set.univ
  domain_open := isOpen_univ
  contains_germ := Set.mem_univ _
  value := fun _ => 0
  analytic := analyticOnNhd_const
  coefficient_germ := rfl

section

open Classical

/-- Representative of one coefficient of the positive background part. -/
def positiveBackgroundOrdinary {Tag : Type} {k : ℕ} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (sign : Bool) (j l : Fin m) (g : FlagExponent m) :
    OrdinaryCoefficient n b ((positiveBackgroundPart C sign j l).array.coeff g) :=
  if h : PositiveAt j g then
    ordinaryCoefficientRewrite (by
      rw [exponentOfCoordinates_coordinates]
      exact (positiveBackgroundPart_coefficient C sign j l g h).symm)
      ((C.backgroundAtlas l).coefficient sign (exponentCoordinates m g))
  else
    ordinaryCoefficientRewrite (by
      simp only [positiveBackgroundPart, ite_eq_right h])
      ordinaryZero

theorem positiveBackgroundOrdinary_value {Tag : Type} {k : ℕ} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (sign : Bool) (j l : Fin m) (g : FlagExponent m)
    (h : PositiveAt j g) (x : ComplexSpace n) :
    (positiveBackgroundOrdinary C sign j l g).value x =
      ((C.backgroundAtlas l).coefficient sign (exponentCoordinates m g)).value x := by
  simp only [positiveBackgroundOrdinary, dite_eq_left h, ordinaryCoefficientRewrite]

theorem positiveBackgroundOrdinary_absent {Tag : Type} {k : ℕ} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (sign : Bool) (j l : Fin m) (g : FlagExponent m)
    (h : ¬ PositiveAt j g) (x : ComplexSpace n) :
    (positiveBackgroundOrdinary C sign j l g).value x = 0 := by
  simp only [positiveBackgroundOrdinary, dite_eq_right h, ordinaryCoefficientRewrite, ordinaryZero]

end

#print axioms ordinaryZero
#print axioms positiveBackgroundOrdinary
#print axioms positiveBackgroundOrdinary_value
#print axioms positiveBackgroundOrdinary_absent

end Hilbert16.ExponentialMonomial
