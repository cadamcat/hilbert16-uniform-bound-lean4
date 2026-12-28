import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.OwningSupportBridge
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Tools.RetestFormalCorrectionPolynomial
import Hilbert16.CleanRoom.Tools.RetestIndependentUnknownArrays
import Hilbert16.ExponentialMonomial.BandProduct
import Hilbert16.OrdinaryProducers.DifferentiatedCoefficient
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayDerivation
import Hilbert16.Retest.BackgroundImplicitWeights
import Hilbert16.Retest.DerivativeSupport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The constant term of the entire ambient formal Jacobian -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.Retest Hilbert16.OrdinaryProducers

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

local notation "array" => Retest.CoefficientArray m (ComplexOrdinaryGerm (Fin.append b u))

/-- A zero owning slice at a nonnegative original array remains nonnegative. -/
theorem owningSliceArray_zero_nonnegative (T : PacketTree m n b) (positive : T.array.IsPositive)
    (sign : Bool) (j : Fin m) (ν : FlagExponent m) (negative : ν < 0) :
    (owningSliceArray T sign j 0).coeff ν = 0 := by
  change (owningSliceArray T sign j 0).toHahnSeries.coeff ν = 0
  rw [owningSliceArray_series,owningSlice_coeff]
  split_ifs with h
  · rw [show Function.update (exponentCoordinates m ν) j 0 = exponentCoordinates m ν from by
      rw [← h j le_rfl,Function.update_eq_self],exponentOfCoordinates_coordinates]
    exact positive sign ν negative
  · rfl

/-- Exponent zero of a zero slice has the original constant coefficient. -/
theorem owningSliceArray_zero_coeff_zero (T : PacketTree m n b) (sign : Bool) (j : Fin m) :
    (owningSliceArray T sign j 0).coeff 0 = (T.array sign).coeff 0 := by
  change (owningSliceArray T sign j 0).toHahnSeries.coeff 0 = _
  rw [owningSliceArray_series,owningSlice_coeff,← exponentOfCoordinates_zero m,exponentCoordinates_ofCoordinates]
  simp [exponentOfCoordinates_zero]
  rfl

/-- The full formal slot derivative has the usual symbolic derivative series. -/
theorem unknownSlotArrayDerivative_series_read (symbols : OwningDerivativeSymbols S.context)
    (i : Fin q) (imaginary sign : Bool) (X : array) :
    (unknownSlotArrayDerivative symbols i imaginary sign X).toHahnSeries =
      differentiatedArraySeries symbols (unknownDerivativeSlot n k i imaginary) sign X := by
  change Retest.CoefficientArray.toHahnSeriesHom (unknownSlotArrayDerivative symbols i imaginary sign X) = _
  simp only [unknownSlotArrayDerivative,differentiatedArraySeries,map_add,map_sum,map_mul,Retest.CoefficientArray.toHahnSeriesHom_apply]

/-- Every surviving Euler-rate contribution is strictly positive when
its source is nonnegative. -/
theorem unknownRateArray_positive (symbols : OwningDerivativeSymbols S.context)
    (i : Fin q) (imaginary sign : Bool) (X : array)
    (positive : ∀ ν, ν < 0 → X.coeff ν = 0) (l : Fin m) :
    ∀ ν ∈ Function.support (exponentWeightArray l X *
      ((symbols l (unknownDerivativeSlot n k i imaginary)).atlas.tree.array sign)).coeff, 0 < ν := by
  rw [mul_comm,exponentWeightArray_eq_eulerHom]
  exact Retest.CoefficientArray.support_rate_euler_positive (complexOrdinaryConst _) l _ X
    (OwningDerivativeSymbol.logRateSupport (symbols l (unknownDerivativeSlot n k i imaginary)) sign)
    (fun ν hν => le_of_not_gt (fun hn => hν (positive ν hn)))

/-- Independent slot differentiation preserves nonnegative support. -/
theorem unknownSlotArrayDerivative_nonnegative (symbols : OwningDerivativeSymbols S.context)
    (i : Fin q) (imaginary sign : Bool) (X : array)
    (positive : ∀ ν, ν < 0 → X.coeff ν = 0) :
    ∀ ν, ν < 0 → (unknownSlotArrayDerivative symbols i imaginary sign X).coeff ν = 0 := by
  intro ν neg
  have rate (l : Fin m) : (exponentWeightArray l X *
      ((symbols l (unknownDerivativeSlot n k i imaginary)).atlas.tree.array sign)).coeff ν = 0 := by
    by_contra h
    exact lt_asymm (unknownRateArray_positive symbols i imaginary sign X positive l ν h) neg
  change coefficientSlotDerivative (unknownDerivativeSlot n k i imaginary) (X.coeff ν) +
    (∑ l, exponentWeightArray l X * ((symbols l (unknownDerivativeSlot n k i imaginary)).atlas.tree.array sign)).coeff ν = 0
  rw [positive ν neg,coefficientSlotDerivative_zero,Retest.CoefficientArray.coeff_sum]
  simp [rate]

/-- Only the ordinary unknown slot derivative contributes at exponent zero. -/
theorem unknownSlotArrayDerivative_coeff_zero (symbols : OwningDerivativeSymbols S.context)
    (i : Fin q) (imaginary sign : Bool) (X : array)
    (positive : ∀ ν, ν < 0 → X.coeff ν = 0) :
    (unknownSlotArrayDerivative symbols i imaginary sign X).coeff 0 =
      coefficientSlotDerivative (unknownDerivativeSlot n k i imaginary) (X.coeff 0) := by
  change (unknownSlotArrayDerivative symbols i imaginary sign X).toHahnSeries.coeff 0 = _
  rw [unknownSlotArrayDerivative_series_read,differentiatedArraySeries_coeff_zero _ _ _ _ positive]

private theorem constant_nonnegative (c : ComplexOrdinaryGerm (Fin.append b u)) :
    ∀ ν, ν < 0 → (Retest.CoefficientArray.constantHom m _ c).coeff ν = 0 := by
  intro ν neg
  simp [Retest.CoefficientArray.coeff_constantHom,ne_of_lt neg]

/-- A full independent Wirtinger derivative preserves nonnegative support. -/
theorem unknownWirtingerArrayDerivative_nonnegative (symbols : OwningDerivativeSymbols S.context)
    (i : Fin q) (sign : Bool) (X : array) (positive : ∀ ν, ν < 0 → X.coeff ν = 0) :
    ∀ ν, ν < 0 → (unknownWirtingerArrayDerivative symbols i sign X).coeff ν = 0 := by
  unfold unknownWirtingerArrayDerivative
  apply Hilbert16.ExponentialMonomial.mul_coeff_nonnegative _ _ (constant_nonnegative _)
  intro ν neg
  change (unknownSlotArrayDerivative symbols i false sign X).coeff ν -
    (Retest.CoefficientArray.constantHom m _ (tailScalarGerm _ Complex.I) *
      unknownSlotArrayDerivative symbols i true sign X).coeff ν = 0
  rw [unknownSlotArrayDerivative_nonnegative _ _ _ _ _ positive ν neg,
    Hilbert16.ExponentialMonomial.mul_coeff_nonnegative _ _ (constant_nonnegative _)
      (unknownSlotArrayDerivative_nonnegative _ _ _ _ _ positive) neg,sub_self]

private theorem constant_mul_coeff_zero (c : ComplexOrdinaryGerm (Fin.append b u)) (X : array) :
    (Retest.CoefficientArray.constantHom m _ c * X).coeff 0 = c * X.coeff 0 := by
  change ((Retest.CoefficientArray.constantHom m _ c * X).toHahnSeries).coeff 0 = _
  rw [Retest.CoefficientArray.toHahnSeries_mul]
  change ((HahnSeries.single 0 c) * X.toHahnSeries).coeff 0 = _
  rw [HahnSeries.coeff_single_mul,sub_zero]
  rfl

/-- The ordinary coefficient of the Wirtinger derivative is the original
real-coordinate derivative of its analytic ordinary germ. -/
theorem unknownWirtingerArrayDerivative_coeff_zero (symbols : OwningDerivativeSymbols S.context)
    (i : Fin q) (sign : Bool) (X : array) (positive : ∀ ν, ν < 0 → X.coeff ν = 0) :
    (unknownWirtingerArrayDerivative symbols i sign X).coeff 0 =
      ComplexOrdinaryGerm.directionalDerivative (Pi.single (Fin.natAdd n i) 1) (X.coeff 0) := by
  unfold unknownWirtingerArrayDerivative
  rw [constant_mul_coeff_zero]
  change tailScalarGerm _ (1/2) * ((unknownSlotArrayDerivative symbols i false sign X).coeff 0 -
    ((Retest.CoefficientArray.constantHom m _ (tailScalarGerm _ Complex.I)) * unknownSlotArrayDerivative symbols i true sign X).coeff 0) = _
  rw [constant_mul_coeff_zero,unknownSlotArrayDerivative_coeff_zero _ _ _ _ _ positive,
    unknownSlotArrayDerivative_coeff_zero _ _ _ _ _ positive,
    coefficientSlotDerivative_unknown,coefficientSlotDerivative_unknown]
  let c := ComplexOrdinaryGerm.directionalDerivative (Pi.single (Fin.natAdd n i) 1) (X.coeff 0)
  change tailScalarGermHom _ (1/2) * (tailScalarGermHom _ 1 * c - tailScalarGermHom _ Complex.I * (tailScalarGermHom _ Complex.I * c)) = c
  rw [map_one,one_mul,← mul_assoc,← map_mul,Complex.I_mul_I,map_neg,map_one,neg_one_mul,sub_neg_eq_add,← two_mul,
    ← mul_assoc,← map_ofNat (tailScalarGermHom _),← map_mul]
  norm_num

#print axioms owningSliceArray_zero_nonnegative
#print axioms unknownSlotArrayDerivative_nonnegative
#print axioms unknownWirtingerArrayDerivative_nonnegative
#print axioms unknownWirtingerArrayDerivative_coeff_zero

end Hilbert16.Blueprint
