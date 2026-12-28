import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundOrdinary
import Hilbert16.ExponentialMonomial.ExponentialOrdinary
import Hilbert16.ExponentialMonomial.IncrementOrdinary
import Hilbert16.PacketCalculus.FormalExponential
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.PacketCalculus.LocalIncrementAlgebra
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Ordinary representatives of an outer product and its exponential

Multiplication by an outer scale is the finite antidiagonal convolution.
Removing the constant term of the formal exponential leaves the strict
increment used by a rate difference. Its constant coefficient is the zero
function.
Source: 04-calculus.tex:317–350.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest
open Set
open scoped BigOperators

variable {m n : ℕ} {b : Space n} {j : Fin m}

section

open Classical

/-- Convolution representative of an outer scale times a local increment. -/
def outerProductOrdinary (outer : CoefficientArray m (ComplexOrdinaryGerm b))
    (O : ∀ ν, OrdinaryCoefficient n b (outer.coeff ν))
    (houter : ∀ ν, outer.coeff ν ≠ 0 → ZeroThrough j ν)
    (a : LocalIncrement j b) (A : ∀ ν, OrdinaryCoefficient n b (a.array.coeff ν))
    (ν : FlagExponent m) :
    OrdinaryCoefficient n b ((LocalIncrement.mulOuter outer houter a).array.coeff ν) := by
  let s := Finset.antidiagonal outer.toHahnSeries.isPWO_support
    a.array.toHahnSeries.isPWO_support ν
  let weight : FlagExponent m × FlagExponent m → ComplexOrdinaryGerm b :=
    fun p => outer.coeff p.1 * a.array.coeff p.2
  refine ordinaryCoefficientRewrite ?_
      (ordinaryCoefficientSum (ι := {p // p ∈ s}) (c := fun p => weight p.val)
        (fun p => ordinaryCoefficientMul (O p.val.1) (A p.val.2)))
  rw [show (LocalIncrement.mulOuter outer houter a).array = outer * a.array from rfl]
  rw [CoefficientArray.coeff_mul]
  exact Finset.sum_coe_sort (s := s) (f := weight)

/-- Representative of one coefficient of `exp(a) - 1`. The constant term is
the zero function. -/
def exponentialIncrementOrdinary (a : LocalIncrement j b)
    (A : ∀ ν, OrdinaryCoefficient n b (a.array.coeff ν)) (ν : FlagExponent m) :
    OrdinaryCoefficient n b (a.exponential.array.coeff ν) :=
  if h : ν = 0 then
    ordinaryCoefficientRewrite (by
      rw [h]
      exact (LocalIncrement.coeff_zero a.exponential).symm) ordinaryZero
  else
    ordinaryCoefficientRewrite (by
      rw [LocalIncrement.exponential_coefficient, ite_eq_right h, sub_zero])
      (exponentialOrdinary a.array (fun μ hμ => (a.positive μ hμ).pos) A ν)

end

#print axioms outerProductOrdinary
#print axioms exponentialIncrementOrdinary

end Hilbert16.ExponentialMonomial
