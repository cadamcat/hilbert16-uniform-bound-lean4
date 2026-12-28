import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientContactBaselines
import Hilbert16.ScalarSubdivision.CoefficientContactFields
import Hilbert16.ScalarSubdivision.CoefficientContactKernels
import Hilbert16.ScalarSubdivision.CoefficientIndexWeights
import Hilbert16.ScalarSubdivision.CoefficientRationalCorrection
import Hilbert16.ScalarSubdivision.CoefficientScalarFactors
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.JointSignedCriticalPreparation
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedDenominatorBounds
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
import Hilbert16.ScalarSubdivision.StateIndependentFactor
/-! # Outer analytic choices fixed before a displacement cutoff -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily argumentCube)

variable {d a M q m n : ℕ} {A : PolynomialFieldFamily d a} {P Q : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {C : RegularCriticalBranch P B n θ}
    {R : RationalScalarData P M q} {earlier : Fin m → Space (a + 1) → ℝ}

/-! ## The signed projection and every later actual disk use one preparation -/

section SignedActualTransport

variable (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (η₀ : ℝ) (b : Bool) {ρ₀ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
      (stateSign_sign b)) ρ₀)
    (hN : ∀ x ∈ (signedNearCenterPiece Q C.center η₀ (stateSign_sign b)).region,
      ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀ (stateSign_sign b)).numerator
        (clockBasePoint (signedNearCenterPiece Q C.center η₀ (stateSign_sign b)) x) ≠ 0)

theorem FullCriticalPreparation.actualSignedNormalizedProjection_argumentExponent_eq
    (c : Fin F.partition.count) (k : Fin (F.prepared c).argumentCount) :
    (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c).argumentExponent k =
      (F.signedNormalizedProjection c b).argumentExponent k :=
  (rfl : (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c).argumentExponent k =
      (F.prepared c).argumentExponent k).trans
    (rfl : (F.prepared c).argumentExponent k =
      (F.signedNormalizedProjection c b).argumentExponent k)

theorem FullCriticalPreparation.actualSignedNormalizedProjection_argumentCoefficient_eq
    (c : Fin F.partition.count) (k : Fin (F.prepared c).argumentCount) :
    (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c).argumentCoefficient k =
      (F.signedNormalizedProjection c b).argumentCoefficient k :=
  (rfl : (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c).argumentCoefficient k =
      (F.prepared c).argumentCoefficient k).trans
    (rfl : (F.prepared c).argumentCoefficient k =
      (F.signedNormalizedProjection c b).argumentCoefficient k)

theorem FullCriticalPreparation.actualSignedNormalizedProjection_exponent_eq
    (c : Fin F.partition.count) (k : Fin (signedNormalizationCount M q)) :
    (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c).exponent k =
      (F.signedNormalizedProjection c b).exponent k :=
  (rfl : (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c).exponent k =
      (F.prepared c).exponent (normalizedSignedSlot n m M q b k)).trans
    (rfl : (F.prepared c).exponent (normalizedSignedSlot n m M q b k) =
      (F.signedNormalizedProjection c b).exponent k)

theorem FullCriticalPreparation.actualSignedNormalizedProjection_unit_prepared
    (c : Fin F.partition.count) (k : Fin (signedNormalizationCount M q)) :
    (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c).unit k =
      (F.prepared c).unit (normalizedSignedSlot n m M q b k) := rfl

theorem FullCriticalPreparation.signedNormalizedProjection_unit_prepared
    (c : Fin F.partition.count) (k : Fin (signedNormalizationCount M q)) :
    (F.signedNormalizedProjection c b).unit k =
      (F.prepared c).unit (normalizedSignedSlot n m M q b k) := rfl

end SignedActualTransport

/-! ## Rooms chosen from the original normalized preparation -/

/-- Normalized scalar factors on one ordinary argument cube.
Source: 09-subdivision.tex:69–76,467–477. -/
structure CoefficientScalarRoom {a s n N q : ℕ} {U : Fin s → Space n → ℝ}
    (E : RealComplexStrongUnits U) (C : CoefficientRationalData s N q)
    (exponents : Fin n → ℚ) (ordinary : Space a → Space n)
    (weights : Fin (n + (N + q)) → ℝ) (ε δ : ℝ) where
  baseline : Space a → ℝ
  count : ℕ
  factors : Fin count → ScalarFactor a (n + (N + q))
  factor_form : ∀ k, ∃ G : BoundedAnalyticField (n + (n + (N + q))),
    ∃ center, ∃ radius : ℝ, ∃ hradius : 0 < radius,
    ∃ hroom : Metric.ball center (2 * radius) ⊆ G.domain,
      factors k = stateIndependentFactor G ordinary center radius hradius hroom
  baseline_ne : ∀ p, ordinary p ∈ argumentCube n → baseline p ≠ 0
  value_one : ∀ k p, (factors k).value p 0 0 = 1
  value_state : ∀ k p X z, (factors k).value p X z = (factors k).value p X 0
  representation : ∀ k p X, ordinary p ∈ argumentCube n →
    (coefficientRationalFunction E C (splitArgumentMap exponents
      (complexify (Fin.append (ordinary p) X)))).re =
        baseline p * (factors k).value p X 0
  small : ∀ p, ordinary p ∈ argumentCube n → ∀ X : Space (n + (N + q)), ‖X‖ < δ →
    (∀ j, |X j| < ε) ∧
      (∃ k, complexify ((factors k).arguments p X 0) ∈
        Metric.ball (factors k).center (factors k).radius) ∧
      ∀ k, |(factors k).value p X 0 - 1| +
        |∑ j, weights j * X j *
          fderiv ℝ (fun Y => (factors k).value p Y 0) X (Pi.single j 1)| < ε

/-- A smaller profile tolerance keeps the same scalar factors.
Source: 09-subdivision.tex:467–477. -/
def CoefficientScalarRoom.of_le {a s n N q : ℕ} {U : Fin s → Space n → ℝ}
    {E : RealComplexStrongUnits U} {C : CoefficientRationalData s N q}
    {exponents : Fin n → ℚ} {ordinary : Space a → Space n}
    {weights : Fin (n + (N + q)) → ℝ} {ε δ δ' : ℝ}
    (room : CoefficientScalarRoom E C exponents ordinary weights ε δ) (hδ' : δ' ≤ δ) :
    CoefficientScalarRoom E C exponents ordinary weights ε δ' where
  baseline := room.baseline
  count := room.count
  factors := room.factors
  factor_form := room.factor_form
  baseline_ne := room.baseline_ne
  value_one := room.value_one
  value_state := room.value_state
  representation := room.representation
  small := fun p hp X hX => room.small p hp X (hX.trans_le hδ')

/-- Normalized contact kernels on one compact baseline family.
Source: 09-subdivision.tex:130–146,467–477. -/
structure CoefficientKernelRoom {s n N q : ℕ} {U : Fin s → Space n → ℝ}
    (V : RealComplexStrongUnits U) (C : CoefficientRationalData s N q) (power : ℝ)
    (exponents : Fin n → ℝ) (clock : Fin (N + q) → ℝ)
    (weights : Fin (1 + (N + q)) → ℝ) (S : Set (Space n)) (ε δ : ℝ) where
  normalization : Space n → ℝ
  count : ℕ
  kernels : Fin count → ScalarFactor n (1 + (N + q))
  kernel_form : ∀ k, ∃ B : BoundedAnalyticField (n + (1 + (N + q))),
    ∃ center, ∃ radius : ℝ, ∃ hradius : 0 < radius,
    ∃ hroom : Metric.ball center (2 * radius) ⊆ B.domain,
      kernels k = stateIndependentFactor B id center radius hradius hroom
  normalization_ne : ∀ y ∈ S, normalization y ≠ 0
  value_one : ∀ k y, (kernels k).value y 0 0 = 1
  value_state : ∀ k y X z, (kernels k).value y X z = (kernels k).value y X 0
  representation : ∀ k y, y ∈ S → ∀ X,
    (coefficientContactFunction V C power exponents clock
      (complexify (Fin.append y X))).re = normalization y * (kernels k).value y X 0
  small : ∀ y ∈ S, ∀ X : Space (1 + (N + q)), ‖X‖ < δ →
    (∀ j, |X j| < ε) ∧
      (∃ k, complexify ((kernels k).arguments y X 0) ∈
        Metric.ball (kernels k).center (kernels k).radius) ∧
      ∀ k, |(kernels k).value y X 0 - 1| +
        |∑ j, weights j * X j *
          fderiv ℝ (fun Y => (kernels k).value y Y 0) X (Pi.single j 1)| < ε

/-- A smaller profile tolerance keeps the same contact kernels.
Source: 09-subdivision.tex:467–477. -/
def CoefficientKernelRoom.of_le {s n N q : ℕ} {U : Fin s → Space n → ℝ}
    {V : RealComplexStrongUnits U} {C : CoefficientRationalData s N q} {power : ℝ}
    {exponents : Fin n → ℝ} {clock : Fin (N + q) → ℝ}
    {weights : Fin (1 + (N + q)) → ℝ} {S : Set (Space n)} {ε δ δ' : ℝ}
    (room : CoefficientKernelRoom V C power exponents clock weights S ε δ) (hδ' : δ' ≤ δ) :
    CoefficientKernelRoom V C power exponents clock weights S ε δ' where
  normalization := room.normalization
  count := room.count
  kernels := room.kernels
  kernel_form := room.kernel_form
  normalization_ne := room.normalization_ne
  value_one := room.value_one
  value_state := room.value_state
  representation := room.representation
  small := fun y hy X hX => room.small y hy X (hX.trans_le hδ')

/-- Scalar factors, contact baselines and contact kernels for one
normalized coefficient index, chosen before a displacement cutoff.
Source: 09-subdivision.tex:563–571. -/
structure PrecutIndexChoice {a s n N q : ℕ} {U : Fin s → Space n → ℝ}
    (E : RealComplexStrongUnits U) (C : CoefficientRationalData s N q)
    (exponents : Fin n → ℚ) (ordinary : Space a → Space n)
    (scalarWeights : Fin (n + (N + q)) → ℝ) (power : ℝ) (clock : Fin (N + q) → ℝ)
    (contactWeights : Fin (1 + (N + q)) → ℝ) (ε : ℝ) where
  scalarδ : ℝ
  kernelδ : ℝ
  contactη : ℝ
  scalarδ_pos : 0 < scalarδ
  scalarδ_le : scalarδ ≤ ε
  kernelδ_pos : 0 < kernelδ
  kernelδ_le : kernelδ ≤ ε
  contactη_pos : 0 < contactη
  contactη_le : contactη ≤ 1 / 2
  scalar : CoefficientScalarRoom E C exponents ordinary scalarWeights ε scalarδ
  baselineSet : Set (Space n)
  baseline_compact : IsCompact baselineSet
  baseline_domain : ∀ y ∈ baselineSet, complexify y ∈ E.toComplexStrongUnits.domain
  baseline_mem : ∀ (b : Fin n → ℝ) (t θ : ℝ), 0 < t → 0 < θ → θ / t < contactη →
    (fun k => b k * Real.rpow (t + θ) (exponents k : ℝ)) ∈ argumentCube n →
    (fun k => b k * Real.rpow t (exponents k : ℝ)) ∈ baselineSet
  kernel : CoefficientKernelRoom E C power (fun k => (exponents k : ℝ)) clock contactWeights
    baselineSet ε kernelδ

/-- The same factors and kernels remain valid for every smaller positive
tolerance, and every smaller contact ratio stays inside the baseline set.
Source: 09-subdivision.tex:563–571. -/
def PrecutIndexChoice.shrink {a s n N q : ℕ} {U : Fin s → Space n → ℝ}
    {E : RealComplexStrongUnits U} {C : CoefficientRationalData s N q}
    {exponents : Fin n → ℚ} {ordinary : Space a → Space n}
    {scalarWeights : Fin (n + (N + q)) → ℝ} {power : ℝ} {clock : Fin (N + q) → ℝ}
    {contactWeights : Fin (1 + (N + q)) → ℝ} {ε δ' η' : ℝ}
    (room : PrecutIndexChoice E C exponents ordinary scalarWeights power clock contactWeights ε)
    (hδs : δ' ≤ room.scalarδ) (hδk : δ' ≤ room.kernelδ) (hη : η' ≤ room.contactη)
    (hδ' : 0 < δ') (hη' : 0 < η') (hδ'ε : δ' ≤ ε) (hη'half : η' ≤ 1 / 2) :
    PrecutIndexChoice E C exponents ordinary scalarWeights power clock contactWeights ε where
  scalarδ := δ'
  kernelδ := δ'
  contactη := η'
  scalarδ_pos := hδ'
  scalarδ_le := hδ'ε
  kernelδ_pos := hδ'
  kernelδ_le := hδ'ε
  contactη_pos := hη'
  contactη_le := hη'half
  scalar := room.scalar.of_le hδs
  baselineSet := room.baselineSet
  baseline_compact := room.baseline_compact
  baseline_domain := room.baseline_domain
  baseline_mem := fun b t θ ht hθ hy hcube =>
    room.baseline_mem b t θ ht hθ (hy.trans_le hη) hcube
  kernel := room.kernel.of_le hδk

theorem PrecutIndexChoice.exists {a s n N q : ℕ} {U : Fin s → Space n → ℝ}
    (E : RealComplexStrongUnits U) (C : CoefficientRationalData s N q)
    (exponents : Fin n → ℚ) (ordinary : Space a → Space n)
    (scalarWeights : Fin (n + (N + q)) → ℝ) (power : ℝ) (clock : Fin (N + q) → ℝ)
    (contactWeights : Fin (1 + (N + q)) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (PrecutIndexChoice E C exponents ordinary scalarWeights power clock
      contactWeights ε) := by
  obtain ⟨S, hS, hSD, η, hη, hηhalf, hmem⟩ :=
    E.toComplexStrongUnits.exists_coefficientContactBaselines (fun k => (exponents k : ℝ))
  obtain ⟨normalization, δk, hδk, hδkε, countk, kernels, hkform, hkne, hkone, hkstate, hkre, hksmall⟩ :=
    exists_coefficientContactKernels E C power (fun k => (exponents k : ℝ)) clock
      contactWeights hS hSD hε
  obtain ⟨baseline, δs, hδs, hδsε, counts, factors, hsform, hsne, hsone, hsstate, hsre, hssmall⟩ :=
    exists_coefficientScalarFactors E C exponents ordinary scalarWeights hε
  exact ⟨{
    scalarδ := δs
    kernelδ := δk
    contactη := η
    scalarδ_pos := hδs
    scalarδ_le := hδsε
    kernelδ_pos := hδk
    kernelδ_le := hδkε
    contactη_pos := hη
    contactη_le := hηhalf
    scalar := {
      baseline := baseline
      count := counts
      factors := factors
      factor_form := hsform
      baseline_ne := hsne
      value_one := hsone
      value_state := hsstate
      representation := hsre
      small := hssmall
    }
    baselineSet := S
    baseline_compact := hS
    baseline_domain := hSD
    baseline_mem := hmem
    kernel := {
      normalization := normalization
      count := countk
      kernels := kernels
      kernel_form := hkform
      normalization_ne := hkne
      value_one := hkone
      value_state := hkstate
      representation := hkre
      small := hksmall
    }
  }⟩

/-- Positive factor and contact tolerances, together with a denominator
coefficient bound, are fixed by the full-branch preparation and a
pole-free radius. They do not depend on a later displacement cutoff.
Source: 09-subdivision.tex:326–340,563–571. -/
theorem FullCriticalPreparation.exists_precut_outer_analytic_choices
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (E : ∀ c : Fin F.partition.count, RealComplexStrongUnits (F.prepared c).unit)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ δ η K : ℝ, 0 < δ ∧ δ ≤ ε ∧ 0 < η ∧ η ≤ 1 / 2 ∧ 1 ≤ K ∧
      (∀ D : Polynomial ℝ, D.natDegree ≤ q →
        (∀ z ∈ Metric.ball (0 : ℂ) (2 * (ρ / 4)), D.eval₂ Complex.ofRealHom z ≠ 0) →
          ∀ k ≤ q, |(normalizedRationalDenominator D).coeff k| ≤ K) ∧
      ∀ (c : Fin F.partition.count) (b : Bool) (r : Fin (max M q + 1)),
        ∃ room : PrecutIndexChoice
          (F.signedNormalizedProjection_units c b (E c))
          (scaledCoefficientCorrectionData (max M q) q r)
          (F.signedNormalizedProjection c b).argumentExponent
          (ordinaryPureData (F.signedNormalizedProjection c b).argumentCoefficient
            (F.signedNormalizedProjection c b).argumentExponent)
          (coefficientCorrectionStateWeight
            (F.signedNormalizedProjection c b).argumentCount (max M q) q r)
          (preparedExponentClockPower (F.signedNormalizedProjection c b) r : ℝ)
          (preparedMixedClockPower (F.signedNormalizedProjection c b) r)
          (coefficientContactStateWeight (max M q) q r) ε,
          room.scalarδ = δ ∧ room.kernelδ = δ ∧ room.contactη = η := by
  obtain ⟨K, hK, hbound⟩ := exists_normalizedDenominator_coefficient_bound q
    (div_pos hρ (by norm_num : (0 : ℝ) < 4))
  classical
  by_cases hcount : F.partition.count = 0
  · refine ⟨ε, 1 / 2, K, hε, le_rfl, by norm_num, le_rfl, hK, hbound, ?_⟩
    intro c _ _
    exact Fin.elim0 (Fin.cast hcount c)
  · let Index := Fin F.partition.count × Bool × Fin (max M q + 1)
    let i0 : Index := (⟨0, Nat.pos_of_ne_zero hcount⟩, false, ⟨0, Nat.succ_pos (max M q)⟩)
    have huniv : (Finset.univ : Finset Index).Nonempty := ⟨i0, Finset.mem_univ i0⟩
    have hloc (i : Index) : Nonempty (PrecutIndexChoice
        (F.signedNormalizedProjection_units i.1 i.2.1 (E i.1))
        (scaledCoefficientCorrectionData (max M q) q i.2.2)
        (F.signedNormalizedProjection i.1 i.2.1).argumentExponent
        (ordinaryPureData (F.signedNormalizedProjection i.1 i.2.1).argumentCoefficient
          (F.signedNormalizedProjection i.1 i.2.1).argumentExponent)
        (coefficientCorrectionStateWeight
          (F.signedNormalizedProjection i.1 i.2.1).argumentCount (max M q) q i.2.2)
        (preparedExponentClockPower (F.signedNormalizedProjection i.1 i.2.1) i.2.2 : ℝ)
        (preparedMixedClockPower (F.signedNormalizedProjection i.1 i.2.1) i.2.2)
        (coefficientContactStateWeight (max M q) q i.2.2) ε) :=
      PrecutIndexChoice.exists _ _ _ _ _ _ _ _ hε
    let choice (i : Index) := Classical.choice (hloc i)
    obtain ⟨iδs, _, hδs⟩ := Finset.exists_min_image (Finset.univ : Finset Index)
      (fun i => (choice i).scalarδ) huniv
    obtain ⟨iδk, _, hδk⟩ := Finset.exists_min_image (Finset.univ : Finset Index)
      (fun i => (choice i).kernelδ) huniv
    obtain ⟨iη, _, hη⟩ := Finset.exists_min_image (Finset.univ : Finset Index)
      (fun i => (choice i).contactη) huniv
    let δ := min (choice iδs).scalarδ (choice iδk).kernelδ
    let η := (choice iη).contactη
    have hδpos : 0 < δ := lt_min (choice iδs).scalarδ_pos (choice iδk).kernelδ_pos
    have hδle : δ ≤ ε := (min_le_left _ _).trans (choice iδs).scalarδ_le
    refine ⟨δ, η, K, hδpos, hδle, (choice iη).contactη_pos, (choice iη).contactη_le,
      hK, hbound, ?_⟩
    intro c b r
    let i : Index := (c, b, r)
    have hδs_le : δ ≤ (choice i).scalarδ :=
      (min_le_left _ _).trans (hδs i (Finset.mem_univ i))
    have hδk_le : δ ≤ (choice i).kernelδ :=
      (min_le_right _ _).trans (hδk i (Finset.mem_univ i))
    have hη_le : η ≤ (choice i).contactη := hη i (Finset.mem_univ i)
    refine ⟨(choice i).shrink hδs_le hδk_le hη_le hδpos (choice iη).contactη_pos hδle
      (choice iη).contactη_le, rfl, rfl, rfl⟩

#print axioms FullCriticalPreparation.actualSignedNormalizedProjection_argumentExponent_eq
#print axioms FullCriticalPreparation.actualSignedNormalizedProjection_exponent_eq
#print axioms FullCriticalPreparation.actualSignedNormalizedProjection_unit_prepared
#print axioms FullCriticalPreparation.signedNormalizedProjection_unit_prepared
#print axioms PrecutIndexChoice.exists
#print axioms FullCriticalPreparation.exists_precut_outer_analytic_choices

end Hilbert16.ScalarSubdivision
