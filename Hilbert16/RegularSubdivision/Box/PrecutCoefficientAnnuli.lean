import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.AnnulusRoomSubdivision
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientAmplitude
import Hilbert16.ScalarSubdivision.CoefficientContactFields
import Hilbert16.ScalarSubdivision.CoefficientIndexWeights
import Hilbert16.ScalarSubdivision.CoefficientMonomialIdentity
import Hilbert16.ScalarSubdivision.CoefficientProfileRegularity
import Hilbert16.ScalarSubdivision.CoefficientRationalCorrection
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.JointSignedCriticalPreparation
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.PrecutOuterAnalyticChoices
import Hilbert16.ScalarSubdivision.PrecutScalarFactorTransport
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactInput
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactScalar
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalProfileData
import Hilbert16.ScalarSubdivision.PreparedRationalTimeProfiles
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
import Hilbert16.ScalarSubdivision.SplitAnalyticField
/-! # Annulus subdivisions from a scalar room fixed before displacement -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular RegAnn)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube GloballySubanalytic GloballySubanalyticOn PreparedFamily
  parameterBase)

/-- Exponent values, not the exponent function, select the ordinary block. -/
theorem splitArgumentMap_exponent_congr_reg {K : Type*} {n m : ℕ} {r s : Fin n → ℚ}
    (hrs : ∀ j, r j = s j) (z : Fin (n + (n + m)) → K) :
    splitArgumentMap r z = splitArgumentMap s z := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · by_cases hz : r j = 0
    · have hs : s j = 0 := (hrs j).symm.trans hz
      simp only [splitArgumentMap, reconstructPureArguments, Fin.append_left, hz, hs, ↓reduceIte]
    · have hs : ¬ s j = 0 := fun hs0 => hz ((hrs j).trans hs0)
      simp only [splitArgumentMap, reconstructPureArguments, Fin.append_left, hz, hs, ↓reduceIte]
  · simp only [splitArgumentMap, Fin.append_right]

/-- Only zero-exponent coordinates of the ordinary block are read. -/
theorem splitArgumentMap_left_congr_reg {K : Type*} {n m : ℕ} (r : Fin n → ℚ)
    {y y' : Fin n → K} (hy : ∀ j, r j = 0 → y j = y' j) (tail : Fin (n + m) → K) :
    splitArgumentMap r (Fin.append y tail) = splitArgumentMap r (Fin.append y' tail) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · by_cases h : r j = 0
    · have hyj : y j = y' j := hy j h
      simp only [splitArgumentMap, reconstructPureArguments, Fin.append_left, h, hyj, ↓reduceIte]
    · simp only [splitArgumentMap, reconstructPureArguments, Fin.append_left, Fin.append_right, h,
        ↓reduceIte]
  · simp only [splitArgumentMap, Fin.append_right]

/-- A unit slot reads the ordinary coordinate or the matching pure-time slot. -/
theorem splitArgumentMap_castAdd_reg {K : Type*} {n m : ℕ} (r : Fin n → ℚ)
    (y : Fin n → K) (tail : Fin (n + m) → K) (j : Fin n) :
    splitArgumentMap r (Fin.append y tail) (Fin.castAdd m j) =
      if r j = 0 then y j else tail (Fin.castAdd m j) := by
  by_cases h : r j = 0
  · simp only [splitArgumentMap, reconstructPureArguments, Fin.append_left, h, ↓reduceIte]
  · simp only [splitArgumentMap, reconstructPureArguments, Fin.append_left, Fin.append_right, h,
      ↓reduceIte]

/-- Slots after the ordinary block are copied from the tail. -/
theorem splitArgumentMap_natAdd_reg {K : Type*} {n m : ℕ} (r : Fin n → ℚ)
    (y : Fin n → K) (tail : Fin (n + m) → K) (j : Fin m) :
    splitArgumentMap r (Fin.append y tail) (Fin.natAdd n j) = tail (Fin.natAdd n j) := by
  simp only [splitArgumentMap, Fin.append_right]

/-- The unit arguments of a coefficient correction are the prepared arguments.
Source: 09-subdivision.tex:384–401. -/
theorem coefficientUnitArguments_correctionInput_reg
    {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))} (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1)) (p : Space a) (τ u : ℝ) :
    coefficientUnitArguments (preparedCoefficientCorrectionInput R Q r p τ u) =
      preparationArguments Q p τ := by
  funext j
  rw [coefficientUnitArguments, preparedCoefficientCorrectionInput, Fin.append_left]

/-- Numerator slots of a coefficient input are the nonleading numerator profiles.
Source: 09-subdivision.tex:384–401. -/
theorem coefficientNumeratorArguments_correctionInput_reg
    {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))} (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1)) (p : Space a) (τ u : ℝ) :
    coefficientNumeratorArguments (preparedCoefficientCorrectionInput R Q r p τ u) =
      (preparedNumeratorCoefficientProfiles R Q r).value p τ u := by
  funext k
  dsimp only [coefficientNumeratorArguments, preparedCoefficientCorrectionInput,
    preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles, numeratorProfiles]
  simp only [ScalarProfiles.value, Fin.append_left, Fin.append_right]

/-- Denominator slots of a coefficient input are the nonleading denominator profiles.
Source: 09-subdivision.tex:384–401. -/
theorem coefficientDenominatorArguments_correctionInput_reg
    {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))} (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1)) (p : Space a) (τ u : ℝ) :
    coefficientDenominatorArguments (preparedCoefficientCorrectionInput R Q r p τ u) =
      (preparedDenominatorCoefficientProfiles R Q).value p τ u := by
  funext k
  dsimp only [coefficientDenominatorArguments, preparedCoefficientCorrectionInput,
    preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles, numeratorProfiles]
  simp only [ScalarProfiles.value, Fin.append_right]

/-- The first block of a coefficient profile is the pure-time profile.
Source: 09-subdivision.tex:233–254,384–401. -/
theorem correctionProfiles_pureTime_coordinate_reg
    {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))} (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1)) (p : Space a) (τ u : ℝ)
    (j : Fin Q.argumentCount) :
    (preparedCoefficientCorrectionProfiles R Q r).value p τ u
        (Fin.castAdd ((Finset.univ.erase r).card +
          (Finset.univ.erase (0 : Fin (q + 1))).card) j) =
      (pureTimeProfiles Q.argumentCoefficient Q.argumentExponent).value p τ u j := by
  dsimp only [preparedCoefficientCorrectionProfiles]
  rw [appendScalarProfiles_value]
  rw (config := { transparency := .default }) [Fin.append_left]

/-- A coefficient profile is the pure-time block followed by the two corrections.
Source: 09-subdivision.tex:233–254,384–401. -/
theorem correctionProfiles_value_append_reg
    {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))} (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1)) (p : Space a) (τ u : ℝ) :
    (preparedCoefficientCorrectionProfiles R Q r).value p τ u =
      Fin.append ((pureTimeProfiles Q.argumentCoefficient Q.argumentExponent).value p τ u)
        (Fin.append ((preparedNumeratorCoefficientProfiles R Q r).value p τ u)
          ((preparedDenominatorCoefficientProfiles R Q).value p τ u)) := by
  dsimp only [preparedCoefficientCorrectionProfiles]
  rw [appendScalarProfiles_value, appendScalarProfiles_value]
  rfl

/-- A numerator slot lies after the ordinary and pure-time blocks. -/
theorem splitArgumentMap_numeratorCoordinate_reg {K : Type*} {n N q : ℕ} (r : Fin n → ℚ)
    (y pure : Fin n → K) (num : Fin N → K) (den : Fin q → K) (k : Fin N) :
    splitArgumentMap r (Fin.append y (Fin.append pure (Fin.append num den)))
        (Fin.natAdd n (Fin.castAdd q k)) = num k := by
  rw [splitArgumentMap_natAdd_reg, Fin.append_right, Fin.append_left]

/-- A denominator slot lies after the numerator block. -/
theorem splitArgumentMap_denominatorCoordinate_reg {K : Type*} {n N q : ℕ} (r : Fin n → ℚ)
    (y pure : Fin n → K) (num : Fin N → K) (den : Fin q → K) (k : Fin q) :
    splitArgumentMap r (Fin.append y (Fin.append pure (Fin.append num den)))
        (Fin.natAdd n (Fin.natAdd N k)) = den k := by
  rw [splitArgumentMap_natAdd_reg, Fin.append_right, Fin.append_right]

/-- The actual coefficient input has the prepared rational formula as its real part.
Source: 09-subdivision.tex:384–401. -/
theorem correctionInput_formula_re_reg
    {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))} (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (E : RealComplexStrongUnits Q.unit)
    (r : Fin (M + 1)) (p : Space a) (τ u : ℝ)
    (hY : complexify (preparationArguments Q p τ) ∈ E.domain) :
    (coefficientRationalFunction E (scaledCoefficientCorrectionData M q r)
        (complexify (preparedCoefficientCorrectionInput R Q r p τ u))).re =
      coefficientRationalFormula (scaledCoefficientCorrectionData M q r)
        (fun k => Q.unit k (preparationArguments Q p τ))
        ((preparedNumeratorCoefficientProfiles R Q r).value p τ u)
        ((preparedDenominatorCoefficientProfiles R Q).value p τ u) := by
  have hunit := coefficientUnitArguments_correctionInput_reg R Q r p τ u
  have hnum := coefficientNumeratorArguments_correctionInput_reg R Q r p τ u
  have hden := coefficientDenominatorArguments_correctionInput_reg R Q r p τ u
  have hdom : complexify (coefficientUnitArguments
      (preparedCoefficientCorrectionInput R Q r p τ u)) ∈ E.domain := by
    rw [hunit]
    exact hY
  rw [coefficientRationalFunction_real E (scaledCoefficientCorrectionData M q r)
      (preparedCoefficientCorrectionInput R Q r p τ u) hdom, Complex.ofReal_re, hunit, hnum, hden]

/-- Real part of a rational correction determined by its three argument blocks.
Source: 09-subdivision.tex:384–401. -/
theorem correction_re_of_arguments_reg {s n N q : ℕ} {U : Fin s → Space n → ℝ}
    (E : RealComplexStrongUnits U) (C : CoefficientRationalData s N q)
    (z : Space (n + (N + q))) (Y : Space n) (num : Space N) (den : Space q)
    (hY : complexify Y ∈ E.domain) (hunit : coefficientUnitArguments z = Y)
    (hnum : coefficientNumeratorArguments z = num)
    (hden : coefficientDenominatorArguments z = den) :
    (coefficientRationalFunction E C (complexify z)).re =
      coefficientRationalFormula C (fun k => U k Y) num den := by
  have hdom : complexify (coefficientUnitArguments z) ∈ E.domain := by
    rw [hunit]
    exact hY
  rw [coefficientRationalFunction_real E C z hdom, Complex.ofReal_re, hunit, hnum, hden]

/-- A scalar room fixed on abstract exponents equals the rational formula
on the reconstructed real argument. Source: 09-subdivision.tex:384–401,467–477. -/
theorem coefficientScalarRoom_real_formula_reg {a s n N q : ℕ} {U : Fin s → Space n → ℝ}
    (E : RealComplexStrongUnits U) (C : CoefficientRationalData s N q)
    (exponents : Fin n → ℚ) (ordinary : Space a → Space n)
    (weights : Fin (n + (N + q)) → ℝ) {ε δ : ℝ}
    (room : CoefficientScalarRoom E C exponents ordinary weights ε δ)
    (k : Fin room.count) (p : Space a) (X : Space (n + (N + q)))
    (hp : ordinary p ∈ argumentCube n)
    (hY : complexify (coefficientUnitArguments
      (splitArgumentMap exponents (Fin.append (ordinary p) X))) ∈ E.domain) :
    room.baseline p * (room.factors k).value p X 0 =
      coefficientRationalFormula C
        (fun j => U j (coefficientUnitArguments
          (splitArgumentMap exponents (Fin.append (ordinary p) X))))
        (coefficientNumeratorArguments
          (splitArgumentMap exponents (Fin.append (ordinary p) X)))
        (coefficientDenominatorArguments
          (splitArgumentMap exponents (Fin.append (ordinary p) X))) := by
  have harg := splitArgumentMap_complexify exponents (Fin.append (ordinary p) X)
  have hrep := room.representation k p X hp
  have hre := (congrArg (fun z => (coefficientRationalFunction E C z).re) harg).symm.trans hrep
  rw [coefficientRationalFunction_real E C
      (splitArgumentMap exponents (Fin.append (ordinary p) X)) hY, Complex.ofReal_re] at hre
  exact hre.symm

/-- The prepared clock change keeps the original physical region.
Source: 09-subdivision.tex:78–105. -/
theorem preparedClockPiece_region_eq_reg {d a N : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    {f : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C f) :
    (preparedClockPiece P hC hopen Q).region = preparedClockRegion P C := rfl

/-- The prepared clock change keeps the original state coordinate.
Source: 09-subdivision.tex:78–105. -/
theorem preparedClockPiece_state_eq_reg {d a N : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    {f : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C f) (x : Space (a + 2)) :
    ((preparedClockPiece P hC hopen Q).coordinate x).2 = (P.coordinate x).2 := rfl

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

/-- Zero-exponent coordinates of the signed projection and of every later
actual disk are the same ordinary arguments.
Source: 09-subdivision.tex:115–146,433–470. -/
theorem precut_signed_ordinary_coordinate_reg
    (c : Fin F.partition.count) (p : Space a) (j : Fin (F.prepared c).argumentCount) :
    ordinaryPureData (F.signedNormalizedProjection c b).argumentCoefficient
        (F.signedNormalizedProjection c b).argumentExponent p j =
      ordinaryPureData
        (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c).argumentCoefficient
        (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c).argumentExponent p j := by
  simp only [ordinaryPureData]
  rw [← FullCriticalPreparation.actualSignedNormalizedProjection_argumentExponent_eq
      F hsub hcoord hscalar η₀ b D hN c j,
    ← FullCriticalPreparation.actualSignedNormalizedProjection_argumentCoefficient_eq
      F hsub hcoord hscalar η₀ b D hN c j]

/-- Later actual disks keep the full preparation's argument count.
Source: 09-subdivision.tex:433–470. -/
theorem precut_actual_argumentCount_reg (c : Fin F.partition.count) :
    (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c).argumentCount =
      (F.prepared c).argumentCount := rfl

/-- The signed projection keeps the full preparation's argument count.
Source: 09-subdivision.tex:433–470. -/
theorem precut_signed_argumentCount_reg (c : Fin F.partition.count) :
    (F.signedNormalizedProjection c b).argumentCount = (F.prepared c).argumentCount := rfl

/-- The later actual family reconstructs its own coefficient input.
Source: 09-subdivision.tex:384–401,433–470. -/
theorem precut_actual_correction_split_reg
    (cell : OpenClockCell F.partition) (r : Fin (max M q + 1)) (p : Space a) (τ u : ℝ) :
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let Rn := D.normalizedData hN
    splitArgumentMap N.argumentExponent
        (Fin.append (ordinaryPureData N.argumentCoefficient N.argumentExponent p)
          ((preparedCoefficientCorrectionProfiles Rn N r).value p τ u)) =
      preparedCoefficientCorrectionInput Rn N r p τ u := by
  intro N Rn
  exact preparedCoefficientCorrectionInput_split Rn N r p τ u

/-- Unit arguments of the later actual input are the original prepared arguments.
Source: 09-subdivision.tex:384–401,433–470. -/
theorem precut_actual_unitCoordinate_reg
    (cell : OpenClockCell F.partition) (r : Fin (max M q + 1)) (p : Space a) (τ u : ℝ)
    (j : Fin (F.prepared cell.val).argumentCount) :
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let Rn := D.normalizedData hN
    coefficientUnitArguments (preparedCoefficientCorrectionInput Rn N r p τ u) j =
      preparationArguments (F.prepared cell.val) p τ j := by
  intro N Rn
  rw [congr_fun (coefficientUnitArguments_correctionInput_reg Rn N r p τ u) j,
    congr_fun (FullCriticalPreparation.actualSignedNormalizedProjection_arguments
      F hsub hcoord hscalar η₀ b D hN cell.val p τ) j]

/-- One signed unit coordinate equals the original prepared argument.
The actual coefficient input is not mentioned.
Source: 09-subdivision.tex:384–401,433–470. -/
theorem precut_signed_split_unitCoordinate_reg
    (cell : OpenClockCell F.partition) (r : Fin (max M q + 1)) (p : Space a) (τ u : ℝ)
    (j : Fin (F.prepared cell.val).argumentCount) :
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let Rn := D.normalizedData hN
    let cards := (Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card
    splitArgumentMap (F.signedNormalizedProjection cell.val b).argumentExponent
        (Fin.append
          (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
            (F.signedNormalizedProjection cell.val b).argumentExponent p)
          ((preparedCoefficientCorrectionProfiles Rn N r).value p τ u))
        (Fin.castAdd cards j) =
      preparationArguments (F.prepared cell.val) p τ j := by
  intro N Rn cards
  rw (config := { transparency := .default }) [splitArgumentMap_castAdd_reg]
  by_cases h0 : (F.signedNormalizedProjection cell.val b).argumentExponent j = 0
  · simp only [h0, ↓reduceIte, ordinaryPureData]
    have hexp : (F.prepared cell.val).argumentExponent j = 0 := by
      rw [show (F.prepared cell.val).argumentExponent j =
        (F.signedNormalizedProjection cell.val b).argumentExponent j from rfl]
      exact h0
    have hcoeff : (F.signedNormalizedProjection cell.val b).argumentCoefficient j p =
        (F.prepared cell.val).argumentCoefficient j p := rfl
    rw [preparationArguments, hexp, hcoeff, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one]
  · simp only [h0, ↓reduceIte]
    have htail := correctionProfiles_pureTime_coordinate_reg Rn N r p τ u j
    rw (config := { transparency := .default }) [htail]
    have hexpN : N.argumentExponent j =
        (F.signedNormalizedProjection cell.val b).argumentExponent j :=
      (rfl : N.argumentExponent j = (F.prepared cell.val).argumentExponent j).trans
        (rfl : (F.prepared cell.val).argumentExponent j =
          (F.signedNormalizedProjection cell.val b).argumentExponent j)
    have hexpP : N.argumentExponent j = (F.prepared cell.val).argumentExponent j := rfl
    have hexpS : (F.signedNormalizedProjection cell.val b).argumentExponent j =
        (F.prepared cell.val).argumentExponent j := hexpN.symm.trans hexpP
    have hcoeffN : N.argumentCoefficient j = (F.prepared cell.val).argumentCoefficient j := rfl
    have hprep : (F.prepared cell.val).argumentExponent j ≠ 0 := fun h => h0 (hexpS.trans h)
    simp only [pureTimeProfiles, ScalarProfiles.value, hexpN, hexpS, hprep, ↓reduceIte,
      Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one, hcoeffN, preparationArguments]

/-- One numerator coordinate of the signed split is the actual numerator profile.
Source: 09-subdivision.tex:384–401,433–470. -/
theorem precut_signed_split_numeratorCoordinate_reg
    (cell : OpenClockCell F.partition) (r : Fin (max M q + 1)) (p : Space a) (τ u : ℝ)
    (k : Fin (Finset.univ.erase r).card) :
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let Rn := D.normalizedData hN
    splitArgumentMap (F.signedNormalizedProjection cell.val b).argumentExponent
        (Fin.append
          (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
            (F.signedNormalizedProjection cell.val b).argumentExponent p)
          ((preparedCoefficientCorrectionProfiles Rn N r).value p τ u))
        (Fin.natAdd (F.prepared cell.val).argumentCount
          (Fin.castAdd (Finset.univ.erase (0 : Fin (q + 1))).card k)) =
      (preparedNumeratorCoefficientProfiles Rn N r).value p τ u k := by
  intro N Rn
  rw (config := { transparency := .default }) [correctionProfiles_value_append_reg Rn N r p τ u]
  rw (config := { transparency := .default }) [splitArgumentMap_numeratorCoordinate_reg]

/-- One denominator coordinate of the signed split is the actual denominator profile.
Source: 09-subdivision.tex:384–401,433–470. -/
theorem precut_signed_split_denominatorCoordinate_reg
    (cell : OpenClockCell F.partition) (r : Fin (max M q + 1)) (p : Space a) (τ u : ℝ)
    (k : Fin (Finset.univ.erase (0 : Fin (q + 1))).card) :
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let Rn := D.normalizedData hN
    splitArgumentMap (F.signedNormalizedProjection cell.val b).argumentExponent
        (Fin.append
          (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
            (F.signedNormalizedProjection cell.val b).argumentExponent p)
          ((preparedCoefficientCorrectionProfiles Rn N r).value p τ u))
        (Fin.natAdd (F.prepared cell.val).argumentCount
          (Fin.natAdd (Finset.univ.erase r).card k)) =
      (preparedDenominatorCoefficientProfiles Rn N).value p τ u k := by
  intro N Rn
  rw (config := { transparency := .default }) [correctionProfiles_value_append_reg Rn N r p τ u]
  rw (config := { transparency := .default }) [splitArgumentMap_denominatorCoordinate_reg]

/-- The later actual correction has the original prepared formula as its real part.
Source: 09-subdivision.tex:384–401,433–470. -/
theorem precut_actual_correction_formula_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1)) (p : Space a) (τ u : ℝ)
    (hY : complexify (preparationArguments (F.prepared cell.val) p τ) ∈ E.domain) :
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let Rn := D.normalizedData hN
    (coefficientRationalFunction
        (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN cell.val E)
        (scaledCoefficientCorrectionData (max M q) q r)
        (complexify (preparedCoefficientCorrectionInput Rn N r p τ u))).re =
      coefficientRationalFormula (scaledCoefficientCorrectionData (max M q) q r)
        (fun k => (F.prepared cell.val).unit (normalizedSignedSlot n m M q b k)
          (preparationArguments (F.prepared cell.val) p τ))
        ((preparedNumeratorCoefficientProfiles Rn N r).value p τ u)
        ((preparedDenominatorCoefficientProfiles Rn N).value p τ u) := by
  intro N Rn
  have hargs := FullCriticalPreparation.actualSignedNormalizedProjection_arguments
    F hsub hcoord hscalar η₀ b D hN cell.val p τ
  have hY' : complexify (preparationArguments N p τ) ∈
      (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN cell.val E).domain := by
    rw [hargs]
    exact hY
  have hform := correctionInput_formula_re_reg Rn N
    (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN cell.val E)
    r p τ u hY'
  rw [hform, hargs]
  rfl

/-- Every signed unit coordinate is the original prepared argument.
Source: 09-subdivision.tex:384–401,433–470. -/
theorem precut_signed_split_unitArguments_reg
    (cell : OpenClockCell F.partition) (r : Fin (max M q + 1)) (p : Space a) (τ u : ℝ) :
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let Rn := D.normalizedData hN
    coefficientUnitArguments
        (splitArgumentMap (F.signedNormalizedProjection cell.val b).argumentExponent
          (Fin.append
            (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
              (F.signedNormalizedProjection cell.val b).argumentExponent p)
            ((preparedCoefficientCorrectionProfiles Rn N r).value p τ u))) =
      preparationArguments (F.prepared cell.val) p τ := by
  intro N Rn
  funext j
  rw [coefficientUnitArguments]
  exact precut_signed_split_unitCoordinate_reg F hsub hcoord hscalar η₀ b D hN cell r p τ u j

/-- Every signed numerator coordinate is the actual numerator profile.
Source: 09-subdivision.tex:384–401,433–470. -/
theorem precut_signed_split_numeratorArguments_reg
    (cell : OpenClockCell F.partition) (r : Fin (max M q + 1)) (p : Space a) (τ u : ℝ) :
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let Rn := D.normalizedData hN
    coefficientNumeratorArguments
        (splitArgumentMap (F.signedNormalizedProjection cell.val b).argumentExponent
          (Fin.append
            (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
              (F.signedNormalizedProjection cell.val b).argumentExponent p)
            ((preparedCoefficientCorrectionProfiles Rn N r).value p τ u))) =
      (preparedNumeratorCoefficientProfiles Rn N r).value p τ u := by
  intro N Rn
  funext k
  rw [coefficientNumeratorArguments]
  exact precut_signed_split_numeratorCoordinate_reg F hsub hcoord hscalar η₀ b D hN cell r p τ u k

/-- Every signed denominator coordinate is the actual denominator profile.
Source: 09-subdivision.tex:384–401,433–470. -/
theorem precut_signed_split_denominatorArguments_reg
    (cell : OpenClockCell F.partition) (r : Fin (max M q + 1)) (p : Space a) (τ u : ℝ) :
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let Rn := D.normalizedData hN
    coefficientDenominatorArguments
        (splitArgumentMap (F.signedNormalizedProjection cell.val b).argumentExponent
          (Fin.append
            (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
              (F.signedNormalizedProjection cell.val b).argumentExponent p)
            ((preparedCoefficientCorrectionProfiles Rn N r).value p τ u))) =
      (preparedDenominatorCoefficientProfiles Rn N).value p τ u := by
  intro N Rn
  funext k
  rw [coefficientDenominatorArguments]
  exact precut_signed_split_denominatorCoordinate_reg F hsub hcoord hscalar η₀ b D hN cell r p τ u k

/-- The pre-cut scalar room equals the original prepared correction formula.
The signed split is read one block at a time.
Source: 09-subdivision.tex:384–401,467–477,563–571. -/
theorem precut_signed_room_formula_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1)) (p : Space a) (τ u : ℝ) {ε δ : ℝ}
    (weights : Fin ((F.signedNormalizedProjection cell.val b).argumentCount +
      ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card)) → ℝ)
    (room : CoefficientScalarRoom
      (F.signedNormalizedProjection_units cell.val b E)
      (scaledCoefficientCorrectionData (max M q) q r)
      (F.signedNormalizedProjection cell.val b).argumentExponent
      (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
        (F.signedNormalizedProjection cell.val b).argumentExponent)
      weights ε δ)
    (k : Fin room.count)
    (hcube : ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
        (F.signedNormalizedProjection cell.val b).argumentExponent p ∈
      argumentCube (F.signedNormalizedProjection cell.val b).argumentCount)
    (hY : complexify (preparationArguments (F.prepared cell.val) p τ) ∈ E.domain) :
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let Rn := D.normalizedData hN
    room.baseline p * (room.factors k).value p
        ((preparedCoefficientCorrectionProfiles Rn N r).value p τ u) 0 =
      coefficientRationalFormula (scaledCoefficientCorrectionData (max M q) q r)
        (fun j => (F.prepared cell.val).unit (normalizedSignedSlot n m M q b j)
          (preparationArguments (F.prepared cell.val) p τ))
        ((preparedNumeratorCoefficientProfiles Rn N r).value p τ u)
        ((preparedDenominatorCoefficientProfiles Rn N).value p τ u) := by
  intro N Rn
  have hunit : coefficientUnitArguments
      (splitArgumentMap (F.signedNormalizedProjection cell.val b).argumentExponent
        (Fin.append
          (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
            (F.signedNormalizedProjection cell.val b).argumentExponent p)
          ((preparedCoefficientCorrectionProfiles Rn N r).value p τ u))) =
      preparationArguments (F.prepared cell.val) p τ :=
    precut_signed_split_unitArguments_reg F hsub hcoord hscalar η₀ b D hN cell r p τ u
  have hnum : coefficientNumeratorArguments
      (splitArgumentMap (F.signedNormalizedProjection cell.val b).argumentExponent
        (Fin.append
          (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
            (F.signedNormalizedProjection cell.val b).argumentExponent p)
          ((preparedCoefficientCorrectionProfiles Rn N r).value p τ u))) =
      (preparedNumeratorCoefficientProfiles Rn N r).value p τ u :=
    precut_signed_split_numeratorArguments_reg F hsub hcoord hscalar η₀ b D hN cell r p τ u
  have hden : coefficientDenominatorArguments
      (splitArgumentMap (F.signedNormalizedProjection cell.val b).argumentExponent
        (Fin.append
          (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
            (F.signedNormalizedProjection cell.val b).argumentExponent p)
          ((preparedCoefficientCorrectionProfiles Rn N r).value p τ u))) =
      (preparedDenominatorCoefficientProfiles Rn N).value p τ u :=
    precut_signed_split_denominatorArguments_reg F hsub hcoord hscalar η₀ b D hN cell r p τ u
  have hdom : complexify (coefficientUnitArguments
      (splitArgumentMap (F.signedNormalizedProjection cell.val b).argumentExponent
        (Fin.append
          (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
            (F.signedNormalizedProjection cell.val b).argumentExponent p)
          ((preparedCoefficientCorrectionProfiles Rn N r).value p τ u)))) ∈
      (F.signedNormalizedProjection_units cell.val b E).domain := by
    rw [hunit]
    exact hY
  have hbase := coefficientScalarRoom_real_formula_reg
    (F.signedNormalizedProjection_units cell.val b E)
    (scaledCoefficientCorrectionData (max M q) q r)
    (F.signedNormalizedProjection cell.val b).argumentExponent
    (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
      (F.signedNormalizedProjection cell.val b).argumentExponent)
    weights room k p ((preparedCoefficientCorrectionProfiles Rn N r).value p τ u) hcube hdom
  rw [hbase]
  rw (config := { transparency := .default }) [hunit, hnum, hden]
  rfl

/-- The later actual clock scalar is the prepared monomial times one pre-cut factor.
Source: 09-subdivision.tex:384–401,467–477. -/
theorem precut_room_clock_scalar_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1)) {ε δ : ℝ}
    (weights : Fin ((F.signedNormalizedProjection cell.val b).argumentCount +
      ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card)) → ℝ)
    (room : CoefficientScalarRoom
      (F.signedNormalizedProjection_units cell.val b E)
      (scaledCoefficientCorrectionData (max M q) q r)
      (F.signedNormalizedProjection cell.val b).argumentExponent
      (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
        (F.signedNormalizedProjection cell.val b).argumentExponent)
      weights ε δ)
    (k : Fin room.count) {x : Space (a + 2)} :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := (T.coordinate x).1
    let u := (L.coordinate x).2
    x ∈ preparedClockRegion L (F.partition.cell cell.val) →
    (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0 →
    (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0 →
    T.scalar p (T.coordinate x) =
      preparedCoefficientAmplitude Rn N r p * room.baseline p *
        Real.rpow τ (preparedCoefficientClockPower Rn N r : ℝ) * u ^ r.val *
        (room.factors k).value p
          ((preparedCoefficientCorrectionProfiles Rn N r).value p τ u) 0 := by
  intro L Rn N T p τ u hx hlead hden
  have hbound := preparedClockPiece_bounded_arguments L
    (F.partition.definableCell cell.val) cell.property N x hx
  have hargs : preparationArguments N p τ ∈ argumentCube N.argumentCount := by
    dsimp only [preparationArguments, p, τ, T]
    exact hbound
  have hdom :=
    (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN cell.val E).cube
      ⟨preparationArguments N p τ, hargs, rfl⟩
  have hY : complexify (preparationArguments (F.prepared cell.val) p τ) ∈ E.domain := by
    rw [FullCriticalPreparation.actualSignedNormalizedProjection_arguments
      F hsub hcoord hscalar η₀ b D hN cell.val p τ] at hdom
    exact hdom
  have hcube : ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
      (F.signedNormalizedProjection cell.val b).argumentExponent p ∈
      argumentCube (F.signedNormalizedProjection cell.val b).argumentCount := by
    have hb := preparedClockPiece_bounded_arguments L
      (F.partition.definableCell cell.val) cell.property
      (F.signedNormalizedProjection cell.val b) x hx
    intro j
    by_cases h0 : (F.signedNormalizedProjection cell.val b).argumentExponent j = 0
    · simpa only [ordinaryPureData, h0, ↓reduceIte, Rat.cast_zero, Real.rpow_eq_pow,
        Real.rpow_zero, mul_one] using hb j
    · simp only [ordinaryPureData, h0, ↓reduceIte, abs_zero, zero_le_one]
  have hact : (coefficientRationalFunction
      (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN cell.val E)
      (scaledCoefficientCorrectionData (max M q) q r)
      (complexify (preparedCoefficientCorrectionInput Rn N r p τ u))).re =
      coefficientRationalFormula (scaledCoefficientCorrectionData (max M q) q r)
        (fun j => (F.prepared cell.val).unit (normalizedSignedSlot n m M q b j)
          (preparationArguments (F.prepared cell.val) p τ))
        ((preparedNumeratorCoefficientProfiles Rn N r).value p τ u)
        ((preparedDenominatorCoefficientProfiles Rn N).value p τ u) :=
    precut_actual_correction_formula_reg F hsub hcoord hscalar η₀ b D hN cell E r p τ u hY
  have hroom := precut_signed_room_formula_reg F hsub hcoord hscalar η₀ b D hN cell E r p τ u
    weights room k hcube hY
  have hid : T.scalar p (T.coordinate x) =
      preparedCoefficientAmplitude Rn N r p *
        Real.rpow τ (preparedCoefficientClockPower Rn N r : ℝ) * u ^ r.val *
        (coefficientRationalFunction
          (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN cell.val E)
          (scaledCoefficientCorrectionData (max M q) q r)
          (complexify (preparedCoefficientCorrectionInput Rn N r p τ u))).re :=
    preparedCoefficientMonomial_scalar_identity Rn
      (F.partition.definableCell cell.val) cell.property N
      (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN cell.val E)
      r hx (ne_of_gt ((signedNearCenterPiece_state_bounds Q C.center η₀
        (stateSign_sign b) hx.1).1)) hlead hden
  have hre := hact.trans hroom.symm
  have htotal := hid.trans (congrArg (fun z => preparedCoefficientAmplitude Rn N r p *
      Real.rpow τ (preparedCoefficientClockPower Rn N r : ℝ) * u ^ r.val * z) hre)
  refine htotal.trans ?_
  ring

/-- A pre-cut scalar room produces annulus pieces on every later small-profile
subpiece of the actual clock chart. Source: 09-subdivision.tex:384–401,467–477,563–571. -/
theorem precut_room_annulus_subdivision_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
    (hlin : (r.val : ℤ) = 1 → preparedCoefficientClockPower (D.normalizedData hN)
      (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val) r ≠ 0)
    {ε δ : ℝ}
    (weights : Fin ((F.signedNormalizedProjection cell.val b).argumentCount +
      ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card)) → ℝ)
    (room : CoefficientScalarRoom
      (F.signedNormalizedProjection_units cell.val b E)
      (scaledCoefficientCorrectionData (max M q) q r)
      (F.signedNormalizedProjection cell.val b).argumentExponent
      (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
        (F.signedNormalizedProjection cell.val b).argumentExponent)
      weights ε δ)
    (hweights : ∀ j, weights j =
      ((preparedCoefficientCorrectionProfiles (D.normalizedData hN)
        (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val) r).statePower
        j : ℝ)) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    ∀ S : ScalarIdentityPiece A,
      S.region ⊆ (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).region →
      S.coordinate = (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).coordinate →
      S.scalar = (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).scalar →
      (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
      (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
      (∀ x ∈ S.region, ‖(preparedCoefficientCorrectionProfiles Rn N r).value
        (fun j => x (Fin.castAdd 2 j)) (S.coordinate x).1 (S.coordinate x).2‖ < δ) →
      ∃ G : ScalarPieceSubdivision S, ∀ k, RegAnn (G.piece k) ε := by
  intro L Rn N S hreg hpiece hscale hlead hden hX
  let ordinary := ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
    (F.signedNormalizedProjection cell.val b).argumentExponent
  let X := preparedCoefficientCorrectionProfiles Rn N r
  have hcount :
      (F.signedNormalizedProjection cell.val b).argumentCount +
        ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card) =
      X.count := rfl
  let factors : Fin room.count → ScalarFactor a X.count := fun k => hcount ▸ room.factors k
  have hordinary (k) : GloballySubanalyticOn S.region
      (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k) := by
    have hparam : GloballySubanalyticOn
        (parameterBase (F.partition.cell cell.val)) (fun p => ordinary p k) := by
      by_cases h0 : (F.signedNormalizedProjection cell.val b).argumentExponent k = 0
      · simpa only [ordinary, ordinaryPureData, h0, ↓reduceIte] using
          (F.signedNormalizedProjection cell.val b).argumentDefinable k
      · simpa only [ordinary, ordinaryPureData, h0, ↓reduceIte, MvPolynomial.eval_C] using
          globallySubanalytic_polynomialGraphOn
            (globallySubanalyticOn_domain
              ((F.signedNormalizedProjection cell.val b).argumentDefinable k))
            (MvPolynomial.C (0 : ℝ))
    exact globallySubanalyticOn_mono
      (preparedParameterDatum_definable L (F.partition.definableCell cell.val) hparam)
      S.region_definable hreg
  have hcoeff (k) : GloballySubanalyticOn S.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))) :=
    globallySubanalyticOn_mono
      (preparedParameterDatum_definable L (F.partition.definableCell cell.val)
        (preparedCoefficientProfiles_definable Rn N r k))
      S.region_definable hreg
  have hcube (x : Space (a + 2)) (hx : x ∈ S.region) :
      ordinary (fun j => x (Fin.castAdd 2 j)) ∈
        argumentCube (F.signedNormalizedProjection cell.val b).argumentCount := by
    have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
      simpa only [preparedClockPiece_region_eq_reg] using hreg hx
    have hb := preparedClockPiece_bounded_arguments L
      (F.partition.definableCell cell.val) cell.property
      (F.signedNormalizedProjection cell.val b) x hmem
    intro j
    by_cases h0 : (F.signedNormalizedProjection cell.val b).argumentExponent j = 0
    · simpa only [ordinary, ordinaryPureData, h0, ↓reduceIte, Rat.cast_zero, Real.rpow_eq_pow,
        Real.rpow_zero, mul_one] using hb j
    · simp only [ordinary, ordinaryPureData, h0, ↓reduceIte, abs_zero, zero_le_one]
  apply exists_annulusRoom_subdivision_reg S ε ordinary X
    (fun x hx => by
      rw [hpiece, preparedClockPiece_state_eq_reg L (F.partition.definableCell cell.val)
        cell.property N x]
      exact (signedNearCenterPiece_state_bounds Q C.center η₀ (stateSign_sign b)
        (hreg hx).1).1)
    hordinary hcoeff factors room.factor_form
    (fun p => preparedCoefficientAmplitude Rn N r p * room.baseline p)
    (preparedCoefficientClockPower Rn N r) r.val hlin
    (fun x hx => mul_ne_zero
      (preparedCoefficientAmplitude_nonzero Rn N r
        (by simpa only [preparedClockPiece_region_eq_reg] using hreg hx) (hlead x hx) (hden x hx))
      (room.baseline_ne _ (hcube x hx)))
    room.value_one room.value_state
  · intro k x hx
    have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
      simpa only [preparedClockPiece_region_eq_reg] using hreg hx
    have hsc := precut_room_clock_scalar_reg F hsub hcoord hscalar η₀ b D hN cell E r weights room k
      (x := x) hmem (hlead x hx) (hden x hx)
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    let p : Space a := fun j => x (Fin.castAdd 2 j)
    let u := (L.coordinate x).2
    have hpow : u ^ r.val = u ^ (r.val : ℤ) := (zpow_natCast u r.val).symm
    dsimp only
    rw [hscale, hpiece]
    exact hsc.trans (congrArg (fun t => preparedCoefficientAmplitude Rn N r p * room.baseline p *
      Real.rpow (T.coordinate x).1 (preparedCoefficientClockPower Rn N r : ℝ) * t *
      (room.factors k).value p
        ((preparedCoefficientCorrectionProfiles Rn N r).value p (T.coordinate x).1 u) 0) hpow)
  · intro x hx
    let p := fun j => x (Fin.castAdd 2 j)
    let Y := X.value p (S.coordinate x).1 (S.coordinate x).2
    have hs := room.small p (hcube x hx) Y (hX x hx)
    refine And.intro hs.1 (And.intro hs.2.1 (fun k => ?_))
    have hk := hs.2.2 k
    have hsum : ∑ j, weights j * Y j *
          fderiv ℝ (fun Z => (room.factors k).value p Z 0) Y (Pi.single j 1) =
        ∑ j, (X.statePower j : ℝ) * Y j *
          fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1) :=
      Finset.sum_congr rfl fun j _ =>
        congrArg (fun w => w * Y j *
          fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1)) (hweights j)
    exact hsum ▸ hk

/-- Index weights on the actual argument count are the correction state powers.
Source: 09-subdivision.tex:213–242,467–477. -/
theorem precut_room_stateWeight_reg
    (cell : OpenClockCell F.partition) (r : Fin (max M q + 1)) :
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let Rn := D.normalizedData hN
    ∀ j : Fin (N.argumentCount +
      ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card)),
      coefficientCorrectionStateWeight N.argumentCount (max M q) q r j =
        ((preparedCoefficientCorrectionProfiles Rn N r).statePower j : ℝ) := by
  intro N Rn j
  exact (preparedCoefficientCorrectionProfiles_stateWeight Rn N r j).symm

/-- Contact state weights do not use the argument count. On the later
actual projection they are the contact profile state powers.
Source: 09-subdivision.tex:122–137,467–477. -/
theorem precut_contact_stateWeight_reg
    (cell : OpenClockCell F.partition) (r : Fin (max M q + 1)) (baseline : Space a → ℝ) :
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let Rn := D.normalizedData hN
    ∀ j : Fin (1 + ((Finset.univ.erase r).card +
      (Finset.univ.erase (0 : Fin (q + 1))).card)),
      coefficientContactStateWeight (max M q) q r j =
        ((preparedCoefficientContactProfiles Rn N r baseline).statePower j : ℝ) := by
  intro N Rn j
  exact (preparedCoefficientContactProfiles_stateWeight Rn N r baseline j).symm

/-- A contact clock shift preserves the actual prepared monomial.
The contact width is part of the chart; the scalar identity itself uses
only the shifted time. Source: 09-subdivision.tex:130–146,384–401,467–477. -/
theorem precut_room_contact_scalar_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
    (baseline : Space a → ℝ) {B : Set (Space a)}
    (hbaseline : GloballySubanalyticOn B baseline) (η : ℝ)
    {x : Space (a + 2)} {θ : ℝ} (hθ : 0 < θ) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let u := (L.coordinate x).2
    let τ := baseline p + θ
    x ∈ preparedClockRegion L (F.partition.cell cell.val) →
    0 < baseline p →
    (T.coordinate x).1 = τ →
    (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0 →
    (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0 →
    (contactClockPiece T hbaseline η).scalar p (θ, u) =
      (preparedCoefficientAmplitude Rn N r p *
          Real.rpow (baseline p) ((preparedCoefficientClockPower Rn N r : ℝ) - 1)) *
        θ * u ^ (r.val : ℤ) *
        (coefficientContactFunction
          (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN cell.val E)
          (scaledCoefficientCorrectionData (max M q) q r)
          (preparedCoefficientClockPower Rn N r : ℝ)
          (fun k => (N.argumentExponent k : ℝ))
          (fun k => ((preparedCoefficientMixedProfiles Rn N r).clockPower k : ℝ))
          (complexify (preparedCoefficientContactInput Rn N r baseline p θ u))).re := by
  intro L Rn N T p u τ hx hbase hclock hlead hden
  let units := F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN cell.val E
  have hu : (L.coordinate x).2 ≠ 0 :=
    ne_of_gt ((signedNearCenterPiece_state_bounds Q C.center η₀ (stateSign_sign b) hx.1).1)
  have hmono := preparedCoefficientMonomial_scalar_identity Rn
    (F.partition.definableCell cell.val) cell.property N units r hx hu hlead hden
  simp only [← zpow_natCast] at hmono
  have hpair : T.coordinate x = (τ, u) := by
    refine Prod.ext hclock ?_
    exact preparedClockPiece_state_eq_reg L (F.partition.definableCell cell.val) cell.property N x
  have hscalar : T.scalar p (baseline p + θ, u) =
      preparedCoefficientAmplitude Rn N r p *
        Real.rpow (baseline p + θ) (preparedCoefficientClockPower Rn N r : ℝ) *
        u ^ (r.val : ℤ) *
        (coefficientRationalFunction units (scaledCoefficientCorrectionData (max M q) q r)
          (complexify (preparedCoefficientCorrectionInput Rn N r p (baseline p + θ) u))).re := by
    have hleft := congrArg (fun z => T.scalar p z) hpair
    have hrhs := hleft.symm.trans hmono
    rw [hclock] at hrhs
    exact hrhs
  exact preparedCoefficientContact_scalar_identity Rn N units r T hbaseline η p hbase hθ u
    (preparedCoefficientAmplitude Rn N r p) (preparedCoefficientClockPower Rn N r : ℝ) r.val hscalar

/-- One kernel stored on the actual contact exponents replaces the
contact correction. Source: 09-subdivision.tex:130–146,467–477. -/
theorem precut_kernel_contact_scalar_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
    (baseline : Space a → ℝ) {B : Set (Space a)}
    (hbaseline : GloballySubanalyticOn B baseline) (η : ℝ)
    {x : Space (a + 2)} {θ : ℝ} (hθ : 0 < θ) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let u := (L.coordinate x).2
    let τ := baseline p + θ
    x ∈ preparedClockRegion L (F.partition.cell cell.val) →
    0 < baseline p →
    (T.coordinate x).1 = τ →
    (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0 →
    (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0 →
    ∀ {S0 : Set (Space N.argumentCount)} {ε0 δ0 : ℝ}
      (room : CoefficientKernelRoom
        (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN cell.val E)
        (scaledCoefficientCorrectionData (max M q) q r)
        (preparedCoefficientClockPower Rn N r : ℝ)
        (fun k => (N.argumentExponent k : ℝ))
        (fun k => ((preparedCoefficientMixedProfiles Rn N r).clockPower k : ℝ))
        (coefficientContactStateWeight (max M q) q r) S0 ε0 δ0)
      (k : Fin room.count),
      preparedCoefficientContactBaseline Rn N baseline p ∈ S0 →
      (contactClockPiece T hbaseline η).scalar p (θ, u) =
        (preparedCoefficientAmplitude Rn N r p *
            Real.rpow (baseline p) ((preparedCoefficientClockPower Rn N r : ℝ) - 1)) *
          θ * u ^ (r.val : ℤ) *
          room.normalization (preparedCoefficientContactBaseline Rn N baseline p) *
          (room.kernels k).value (preparedCoefficientContactBaseline Rn N baseline p)
            ((preparedCoefficientContactProfiles Rn N r baseline).value p θ u) 0 := by
  intro L Rn N T p u τ hx hbase hclock hlead hden S0 ε0 δ0 room k hy
  have hcontact := precut_room_contact_scalar_reg F hsub hcoord hscalar η₀ b D hN cell E r baseline
    hbaseline η hθ hx hbase hclock hlead hden
  simp only [preparedCoefficientContactInput] at hcontact
  have hre := room.representation k (preparedCoefficientContactBaseline Rn N baseline p) hy
    ((preparedCoefficientContactProfiles Rn N r baseline).value p θ u)
  dsimp only [p, u] at hre
  rw [hre] at hcontact
  exact hcontact.trans (by ring)

#print axioms splitArgumentMap_exponent_congr_reg
#print axioms splitArgumentMap_left_congr_reg
#print axioms splitArgumentMap_castAdd_reg
#print axioms splitArgumentMap_natAdd_reg
#print axioms coefficientNumeratorArguments_correctionInput_reg
#print axioms coefficientDenominatorArguments_correctionInput_reg
#print axioms correctionProfiles_pureTime_coordinate_reg
#print axioms coefficientUnitArguments_correctionInput_reg
#print axioms preparedClockPiece_region_eq_reg
#print axioms preparedClockPiece_state_eq_reg
#print axioms precut_signed_ordinary_coordinate_reg
#print axioms precut_actual_argumentCount_reg
#print axioms precut_signed_argumentCount_reg
#print axioms precut_actual_correction_split_reg
#print axioms precut_actual_unitCoordinate_reg
#print axioms precut_signed_split_unitCoordinate_reg
#print axioms correctionProfiles_value_append_reg
#print axioms splitArgumentMap_numeratorCoordinate_reg
#print axioms splitArgumentMap_denominatorCoordinate_reg
#print axioms correctionInput_formula_re_reg
#print axioms correction_re_of_arguments_reg
#print axioms coefficientScalarRoom_real_formula_reg
#print axioms precut_signed_split_numeratorCoordinate_reg
#print axioms precut_signed_split_denominatorCoordinate_reg
#print axioms precut_actual_correction_formula_reg
#print axioms precut_signed_split_unitArguments_reg
#print axioms precut_signed_split_numeratorArguments_reg
#print axioms precut_signed_split_denominatorArguments_reg
#print axioms precut_signed_room_formula_reg
#print axioms precut_room_clock_scalar_reg
#print axioms precut_room_annulus_subdivision_reg
#print axioms precut_room_stateWeight_reg
#print axioms precut_contact_stateWeight_reg
#print axioms precut_room_contact_scalar_reg
#print axioms precut_kernel_contact_scalar_reg

end Hilbert16.ScalarSubdivision
