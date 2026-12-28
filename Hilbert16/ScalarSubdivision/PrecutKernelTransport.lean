import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientContactFields
import Hilbert16.ScalarSubdivision.CoefficientIndexWeights
import Hilbert16.ScalarSubdivision.CoefficientMonomialIdentity
import Hilbert16.ScalarSubdivision.CoefficientRationalCorrection
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ContactArgumentMap
import Hilbert16.ScalarSubdivision.ContactComplexPowers
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.JointSignedCriticalPreparation
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.PrecutOuterAnalyticChoices
import Hilbert16.ScalarSubdivision.PrecutScalarFactorTransport
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
/-! # Actual contact kernels from a signed pre-cut room -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

/-- Equal exponents and equal mixed clock powers give the same contact
argument. Each coordinate is rewritten on its own.
Source: 09-subdivision.tex:122–146. -/
theorem contactArgumentMap_index_congr {n m : ℕ}
    {r r' : Fin n → ℝ} {a a' : Fin m → ℝ}
    (hr : ∀ j, r j = r' j) (ha : ∀ j, a j = a' j)
    (z : ComplexSpace (n + (1 + m))) :
    contactArgumentMap r a z = contactArgumentMap r' a' z := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [contactArgumentMap, Fin.append_left]
    rw [hr j]
  · simp only [contactArgumentMap, Fin.append_right]
    rw [ha j]

/-- A contact field depends on its units, monomial power, argument
exponents and mixed clock only through their values.
Source: 09-subdivision.tex:130–146,467–477. -/
theorem coefficientContactFunction_index_congr
    {s n N q : ℕ} {U U' : Fin s → Space n → ℝ}
    {V : RealComplexStrongUnits U} {V' : RealComplexStrongUnits U'}
    {C : CoefficientRationalData s N q} {power power' : ℝ}
    {exponents exponents' : Fin n → ℝ} {clock clock' : Fin (N + q) → ℝ}
    (hV : ∀ k z, V.value k z = V'.value k z) (hp : power = power')
    (he : ∀ j, exponents j = exponents' j) (hc : ∀ j, clock j = clock' j)
    (z : ComplexSpace (n + (1 + (N + q)))) :
    coefficientContactFunction V C power exponents clock z =
      coefficientContactFunction V' C power' exponents' clock' z := by
  unfold coefficientContactFunction
  rw [hp, contactArgumentMap_index_congr he hc z]
  apply congrArg (fun w => contactComplexPower (power' - 1)
    (contactArgument n (N + q) z) * w)
  unfold coefficientRationalFunction
  apply congrArg (fun U => coefficientRationalFormula C U
    (coefficientNumeratorArguments (contactArgumentMap exponents' clock' z))
    (coefficientDenominatorArguments (contactArgumentMap exponents' clock' z)))
  funext k
  exact hV k (coefficientUnitArguments (contactArgumentMap exponents' clock' z))

/-- The same kernels represent the contact field after its units, power
and index data are replaced by equal values.
Source: 09-subdivision.tex:130–146,467–477. -/
def CoefficientKernelRoom.of_contactIndex
    {s n N q : ℕ} {U U' : Fin s → Space n → ℝ}
    {V : RealComplexStrongUnits U} {C : CoefficientRationalData s N q}
    {power : ℝ} {exponents : Fin n → ℝ} {clock : Fin (N + q) → ℝ}
    {weights : Fin (1 + (N + q)) → ℝ} {S : Set (Space n)} {ε δ : ℝ}
    (room : CoefficientKernelRoom V C power exponents clock weights S ε δ)
    (V' : RealComplexStrongUnits U') (hV : ∀ k z, V.value k z = V'.value k z)
    {power' : ℝ} (hp : power = power')
    {exponents' : Fin n → ℝ} (he : ∀ j, exponents j = exponents' j)
    {clock' : Fin (N + q) → ℝ} (hc : ∀ j, clock j = clock' j) :
    CoefficientKernelRoom V' C power' exponents' clock' weights S ε δ where
  normalization := room.normalization
  count := room.count
  kernels := room.kernels
  kernel_form := room.kernel_form
  normalization_ne := room.normalization_ne
  value_one := room.value_one
  value_state := room.value_state
  representation := fun k y hy X =>
    (congrArg Complex.re (coefficientContactFunction_index_congr hV hp he hc
      (complexify (Fin.append y X)))).symm.trans (room.representation k y hy X)
  small := room.small

variable {d a M q m n : ℕ} {A : PolynomialFieldFamily d a} {P Q : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {C : RegularCriticalBranch P B n θ}
    {R : RationalScalarData P M q} {earlier : Fin m → Space (a + 1) → ℝ}

variable (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (η₀ : ℝ) (b : Bool) {ρ₀ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
      (stateSign_sign b)) ρ₀)
    (hN : ∀ x ∈ (signedNearCenterPiece Q C.center η₀ (stateSign_sign b)).region,
      ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀ (stateSign_sign b)).numerator
        (clockBasePoint (signedNearCenterPiece Q C.center η₀ (stateSign_sign b)) x) ≠ 0)

/-- Each mixed clock power of a later actual disk is the signed power
at the same coefficient slot.
Source: 09-subdivision.tex:384–401,433–470. -/
theorem FullCriticalPreparation.actual_signed_mixedClockPower_eq
    (c : Fin F.partition.count) (r : Fin (max M q + 1))
    (k : Fin ((Finset.univ.erase r).card +
      (Finset.univ.erase (0 : Fin (q + 1))).card)) :
    preparedMixedClockPower
        (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c) r k =
      preparedMixedClockPower (F.signedNormalizedProjection c b) r k := by
  dsimp only [preparedMixedClockPower] at k ⊢
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp only [Fin.append_left]
    rw [F.actualSignedNormalizedProjection_exponent_eq hsub hcoord hscalar η₀ b D hN c
        (scaledNumeratorSlot (max M q) q (nonleadingIndex r j)),
      F.actualSignedNormalizedProjection_exponent_eq hsub hcoord hscalar η₀ b D hN c
        (scaledNumeratorSlot (max M q) q r)]
  · simp only [Fin.append_right]
    rw [F.actualSignedNormalizedProjection_exponent_eq hsub hcoord hscalar η₀ b D hN c
        (scaledDenominatorSlot (max M q) q (nonleadingIndex (0 : Fin (q + 1)) j)),
      F.actualSignedNormalizedProjection_exponent_eq hsub hcoord hscalar η₀ b D hN c
        (scaledDenominatorSlot (max M q) q 0)]

/-- The old-clock monomial power of a later actual disk is the signed
exponent power.
Source: 09-subdivision.tex:384–401,433–470. -/
theorem FullCriticalPreparation.actual_signed_coefficientClockPower_eq
    (c : Fin F.partition.count) (r : Fin (max M q + 1)) :
    preparedCoefficientClockPower (D.normalizedData hN)
        (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c) r =
      preparedExponentClockPower (F.signedNormalizedProjection c b) r := by
  dsimp only [preparedCoefficientClockPower, preparedExponentClockPower]
  rw [F.actualSignedNormalizedProjection_exponent_eq hsub hcoord hscalar η₀ b D hN c
      (scaledScaleSlot (max M q) q),
    F.actualSignedNormalizedProjection_exponent_eq hsub hcoord hscalar η₀ b D hN c
      (scaledNumeratorSlot (max M q) q r),
    F.actualSignedNormalizedProjection_exponent_eq hsub hcoord hscalar η₀ b D hN c
      (scaledDenominatorSlot (max M q) q 0),
    F.actualSignedNormalizedProjection_exponent_eq hsub hcoord hscalar η₀ b D hN c
      (scaledClockSlot (max M q) q)]

/-- Later actual disks keep the signed projection's argument count.
Source: 09-subdivision.tex:433–470. -/
theorem FullCriticalPreparation.actual_signed_argumentCount_eq
    (c : Fin F.partition.count) :
    (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c).argumentCount =
      (F.signedNormalizedProjection c b).argumentCount :=
  (rfl : (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c).argumentCount =
      (F.prepared c).argumentCount).trans
    (rfl : (F.prepared c).argumentCount =
      (F.signedNormalizedProjection c b).argumentCount)

/-- Signed and actual selections evaluate to the same rational correction.
Source: 09-subdivision.tex:69–76,326–340,433–470. -/
theorem coefficientRationalFunction_signed_actual
    (c : Fin F.partition.count)
    (E : RealComplexStrongUnits (F.prepared c).unit)
    {N q' : ℕ} (C : CoefficientRationalData (signedNormalizationCount M q) N q')
    (z : ComplexSpace ((F.prepared c).argumentCount + (N + q'))) :
    coefficientRationalFunction (F.signedNormalizedProjection_units c b E) C z =
      coefficientRationalFunction
        (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN c E) C z := by
  unfold coefficientRationalFunction
  refine congrArg (fun U => coefficientRationalFormula C U
    (coefficientNumeratorArguments z) (coefficientDenominatorArguments z)) ?_
  funext k
  exact (F.signedNormalizedProjection_units_value c b E k (coefficientUnitArguments z)).trans
    (F.actualSignedNormalizedProjection_units_value hsub hcoord hscalar η₀ b D hN c E k
      (coefficientUnitArguments z)).symm

/-- The signed and actual selections define one contact field.
Source: 09-subdivision.tex:130–146,433–470. -/
theorem coefficientContactFunction_signed_actual
    (c : Fin F.partition.count)
    (E : RealComplexStrongUnits (F.prepared c).unit)
    {N q' : ℕ} (C : CoefficientRationalData (signedNormalizationCount M q) N q')
    (power : ℝ) (exponents : Fin (F.prepared c).argumentCount → ℝ)
    (clock : Fin (N + q') → ℝ)
    (z : ComplexSpace ((F.prepared c).argumentCount + (1 + (N + q')))) :
    coefficientContactFunction (F.signedNormalizedProjection_units c b E) C power exponents clock z =
      coefficientContactFunction
        (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN c E)
        C power exponents clock z := by
  unfold coefficientContactFunction
  refine congrArg (fun w => contactComplexPower (power - 1)
    (contactArgument (F.prepared c).argumentCount (N + q') z) * w) ?_
  exact coefficientRationalFunction_signed_actual F hsub hcoord hscalar η₀ b D hN c E C
    (contactArgumentMap exponents clock z)

/-- A signed contact kernel represents the actual contact field at any
exponents and mixed clock that agree with the signed data pointwise.
Source: 09-subdivision.tex:130–146,433–477. -/
theorem precut_kernel_abstract_contact_re
    (c : Fin F.partition.count)
    (E : RealComplexStrongUnits (F.prepared c).unit)
    (r : Fin (max M q + 1))
    {S : Set (Space (F.prepared c).argumentCount)} {ε δ : ℝ}
    (room : CoefficientKernelRoom
      (F.signedNormalizedProjection_units c b E)
      (scaledCoefficientCorrectionData (max M q) q r)
      (preparedExponentClockPower (F.signedNormalizedProjection c b) r : ℝ)
      (fun k => ((F.signedNormalizedProjection c b).argumentExponent k : ℝ))
      (preparedMixedClockPower (F.signedNormalizedProjection c b) r)
      (coefficientContactStateWeight (max M q) q r) S ε δ)
    (power : ℝ)
    (exponents : Fin (F.prepared c).argumentCount → ℝ)
    (clock : Fin ((Finset.univ.erase r).card +
      (Finset.univ.erase (0 : Fin (q + 1))).card) → ℝ)
    (hp : power =
      (preparedExponentClockPower (F.signedNormalizedProjection c b) r : ℝ))
    (he : ∀ j, ((F.signedNormalizedProjection c b).argumentExponent j : ℝ) = exponents j)
    (hc : ∀ j, preparedMixedClockPower (F.signedNormalizedProjection c b) r j = clock j)
    (k : Fin room.count)
    (y : Space (F.prepared c).argumentCount) (hy : y ∈ S)
    (X : Space (1 + ((Finset.univ.erase r).card +
      (Finset.univ.erase (0 : Fin (q + 1))).card))) :
    (coefficientContactFunction
        (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN c E)
        (scaledCoefficientCorrectionData (max M q) q r)
        power exponents clock
        (complexify (Fin.append y X))).re =
      room.normalization y * (room.kernels k).value y X 0 := by
  let z := complexify (Fin.append y X)
  have hdata := coefficientContactFunction_index_congr
    (V := F.signedNormalizedProjection_units c b E)
    (V' := F.signedNormalizedProjection_units c b E)
    (C := scaledCoefficientCorrectionData (max M q) q r)
    (power := (preparedExponentClockPower (F.signedNormalizedProjection c b) r : ℝ))
    (power' := power)
    (exponents := fun j => ((F.signedNormalizedProjection c b).argumentExponent j : ℝ))
    (exponents' := exponents)
    (clock := preparedMixedClockPower (F.signedNormalizedProjection c b) r)
    (clock' := clock)
    (fun (_k : Fin (signedNormalizationCount M q))
      (_z : ComplexSpace (F.prepared c).argumentCount) => rfl)
    hp.symm he hc z
  have hunits := coefficientContactFunction_signed_actual F hsub hcoord hscalar η₀ b D hN
    c E (scaledCoefficientCorrectionData (max M q) q r) power exponents clock z
  exact (congrArg Complex.re (hdata.trans hunits)).symm.trans (room.representation k y hy X)

#print axioms contactArgumentMap_index_congr
#print axioms coefficientContactFunction_index_congr
#print axioms CoefficientKernelRoom.of_contactIndex
#print axioms FullCriticalPreparation.actual_signed_mixedClockPower_eq
#print axioms FullCriticalPreparation.actual_signed_coefficientClockPower_eq
#print axioms FullCriticalPreparation.actual_signed_argumentCount_eq
#print axioms coefficientRationalFunction_signed_actual
#print axioms coefficientContactFunction_signed_actual
#print axioms precut_kernel_abstract_contact_re

end Hilbert16.ScalarSubdivision
