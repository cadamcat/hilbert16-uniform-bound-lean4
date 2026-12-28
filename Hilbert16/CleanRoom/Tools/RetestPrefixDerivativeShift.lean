import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Tools.RetestFormalOwningSlices
import Hilbert16.CleanRoom.Tools.RetestProperPrefixDerivative
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
/-! # Formal translation of a differentiated proper-prefix coefficient -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols
open Set Classical Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {p : Fin m}

local notation "Array" => Hilbert16.Retest.CoefficientArray m (ComplexOrdinaryGerm b)
local notation "Series" => HahnSeries (FlagExponent m) (ComplexOrdinaryGerm b)

/-- An independent ordinary coefficient derivative is unaffected by
translating the coefficient's exponent. -/
theorem slotDerivativeArray_shift (g : FlagExponent m) (slot : ComplexDerivativeSlot (n+k)) (A : Array) :
    slotDerivativeArray slot (A.shift g) = (slotDerivativeArray slot A).shift g := by
  apply Hilbert16.Retest.CoefficientArray.ext
  funext ν
  change coefficientSlotDerivative slot ((A.shift g).coeff ν) = ((slotDerivativeArray slot A).shift g).coeff ν
  rw [Hilbert16.Retest.CoefficientArray.coeff_shift,Hilbert16.Retest.CoefficientArray.coeff_shift]
  rfl

/-- A later Euler weight is unchanged by a shift supported strictly
before that owning band. -/
theorem exponentWeightArray_shift (g : FlagExponent m) (q : Fin m)
    (zero : exponentCoordinates m g q = 0) (A : Array) :
    exponentWeightArray q (A.shift g) = (exponentWeightArray q A).shift g := by
  apply Hilbert16.Retest.CoefficientArray.ext
  funext ν
  have h := congrFun (exponentCoordinates_add_exact (ν-g) g) q
  rw [sub_add_cancel,Pi.add_apply,zero,add_zero] at h
  change ComplexOrdinaryGerm.ofFun (fun _ => (exponentCoordinates m ν q : ℂ)) analyticAt_const *
      (A.shift g).coeff ν = ((exponentWeightArray q A).shift g).coeff ν
  rw [Hilbert16.Retest.CoefficientArray.coeff_shift,Hilbert16.Retest.CoefficientArray.coeff_shift]
  change _ = ComplexOrdinaryGerm.ofFun (fun _ => (exponentCoordinates m (ν-g) q : ℂ)) analyticAt_const * A.coeff (ν-g)
  rw [h]

/-- The formal operation of differentiating an extracted proper-prefix
coefficient commutes with removal of its fixed earlier monomial. -/
theorem properPrefixDerivativeSeries_shift (symbols : OwningDerivativeSymbols C)
    (slot : ComplexDerivativeSlot (n+k)) (sign : Bool) (g : FlagExponent m)
    (before : ∀ q : Fin m, p ≤ q → exponentCoordinates m g q = 0) (A : Array) :
    properPrefixDerivativeSeries (p := p) symbols slot sign (A.shift g) =
      HahnSeries.single g (1 : ComplexOrdinaryGerm b) * properPrefixDerivativeSeries (p := p) symbols slot sign A := by
  have shift (X : Array) : (X.shift g).toHahnSeries = HahnSeries.single g (1 : ComplexOrdinaryGerm b) * X.toHahnSeries := by
    simp only [Hilbert16.Retest.CoefficientArray.shift,Hilbert16.Retest.CoefficientArray.monomial,
      Hilbert16.Retest.CoefficientArray.toHahnSeries_mul,Hilbert16.Retest.CoefficientArray.toHahnSeries_single]
  unfold properPrefixDerivativeSeries
  rw [slotDerivativeArray_shift,shift,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  split_ifs with h
  · rw [exponentWeightArray_shift g q (before q h),shift,mul_assoc]
  · simp

/-- A tail array whose extracted earlier exponents have been reset to
zero is differentiated by exactly the full formal independent rule:
every earlier Euler weight has become zero. -/
theorem properPrefixDerivativeSeries_eq_full (symbols : OwningDerivativeSymbols C)
    (slot : ComplexDerivativeSlot (n+k)) (sign : Bool) (A : Array)
    (support : ∀ ν, A.coeff ν ≠ 0 → ∀ q : Fin m, q < p → exponentCoordinates m ν q = 0) :
    properPrefixDerivativeSeries (p := p) symbols slot sign A = differentiatedArraySeries symbols slot sign A := by
  unfold properPrefixDerivativeSeries differentiatedArraySeries
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  split_ifs with h
  · rfl
  · have zero : exponentWeightArray q A = 0 := by
      apply Hilbert16.Retest.CoefficientArray.ext
      funext ν
      change _ * A.coeff ν = 0
      by_cases hz : A.coeff ν = 0
      · rw [hz,mul_zero]
      · let c : ComplexOrdinaryGerm b := ComplexOrdinaryGerm.ofFun (fun _ => (exponentCoordinates m ν q : ℂ)) analyticAt_const
        change c * A.coeff ν = 0
        have eq : c = 0 := by
          apply Subtype.ext
          simp [c,support ν hz q (lt_of_not_ge h),ComplexOrdinaryGerm.ofFun]
          rfl
        rw [eq,zero_mul]
    rw [zero]
    simp

#print axioms properPrefixDerivativeSeries_shift
#print axioms properPrefixDerivativeSeries_eq_full

end Hilbert16.OwningSymbols
