import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundOrdinary
import Hilbert16.PacketCalculus.LocalIncrementAlgebra
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.DerivativeSupport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Ordinary arithmetic of a positive local increment

Addition, a scalar germ weight and a finite sum act coefficientwise on the
representatives of a strict local increment. The resulting function is the
same arithmetic combination of the input functions.
Source: 04-calculus.tex:317–329.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest
open Set Filter
open scoped BigOperators Topology

variable {m n : ℕ} {b : Space n} {j : Fin m}

/-- Sum of two holomorphic coefficient representatives. -/
def ordinaryAdd {c d : ComplexOrdinaryGerm b}
    (A : OrdinaryCoefficient n b c) (B : OrdinaryCoefficient n b d) :
    OrdinaryCoefficient n b (c + d) where
  domain := A.domain ∩ B.domain
  domain_open := A.domain_open.inter B.domain_open
  contains_germ := ⟨A.contains_germ, B.contains_germ⟩
  value := fun x => A.value x + B.value x
  analytic := (A.analytic.mono inter_subset_left).add (B.analytic.mono inter_subset_right)
  coefficient_germ := by
    change ((fun t : Space n => A.value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) +
      ((fun t : Space n => B.value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) = _
    rw [A.coefficient_germ, B.coefficient_germ]
    rfl

/-- The zero increment has the zero representative at every exponent. -/
def zeroIncrementOrdinary (ν : FlagExponent m) :
    OrdinaryCoefficient n b ((LocalIncrement.zero j b).array.coeff ν) :=
  ordinaryCoefficientRewrite (by simp [LocalIncrement.zero]) ordinaryZero

/-- A scalar germ weight multiplies every coefficient representative. -/
def scaledOrdinary (c : ComplexOrdinaryGerm b) (C : OrdinaryCoefficient n b c)
    (a : LocalIncrement j b) (A : ∀ ν, OrdinaryCoefficient n b (a.array.coeff ν))
    (ν : FlagExponent m) :
    OrdinaryCoefficient n b ((LocalIncrement.scale c a).array.coeff ν) :=
  ordinaryCoefficientRewrite (by simp [LocalIncrement.scale])
    (ordinaryCoefficientMul C (A ν))

/-- Coefficientwise sum of two increment representatives. -/
def addedOrdinary (a c : LocalIncrement j b)
    (A : ∀ ν, OrdinaryCoefficient n b (a.array.coeff ν))
    (C : ∀ ν, OrdinaryCoefficient n b (c.array.coeff ν)) (ν : FlagExponent m) :
    OrdinaryCoefficient n b ((a.add c).array.coeff ν) :=
  ordinaryCoefficientRewrite (by
    simp [LocalIncrement.add, CoefficientArray.coeff_add, Pi.add_apply])
    (ordinaryAdd (A ν) (C ν))

/-- Coefficientwise sum over a finite index. -/
def summedOrdinary {ι : Type} [Fintype ι] (a : ι → LocalIncrement j b)
    (A : ∀ i ν, OrdinaryCoefficient n b ((a i).array.coeff ν)) (ν : FlagExponent m) :
    OrdinaryCoefficient n b ((LocalIncrement.sum a).array.coeff ν) :=
  ordinaryCoefficientRewrite (by
    rw [show (LocalIncrement.sum a).array = ∑ i, (a i).array from rfl]
    rw [CoefficientArray.coeff_sum])
    (ordinaryCoefficientSum (fun i => A i ν))

#print axioms ordinaryAdd
#print axioms zeroIncrementOrdinary
#print axioms scaledOrdinary
#print axioms addedOrdinary
#print axioms summedOrdinary

end Hilbert16.ExponentialMonomial
