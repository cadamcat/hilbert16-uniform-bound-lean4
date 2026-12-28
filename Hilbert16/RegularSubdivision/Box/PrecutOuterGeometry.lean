import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.ActualCoefficientAnnuli
import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientProfileBounds
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.JointSignedCriticalPreparation
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearCenterClockPieces
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.PrecutProfileComparison
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactInput
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
import Hilbert16.ScalarSubdivision.SignedOuterCoefficientRatios
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Outer monomial margins chosen before a displacement cutoff -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- A selected numerator index past the degree bound does not exist.
Source: 09-subdivision.tex:433–477. -/
theorem no_outer_degree_index_reg {n : ℕ} (h : max M q < n + 1) :
    ¬ ∃ r : Fin (max M q + 1), r.val = n + 1 := by
  rintro ⟨r, hr⟩
  have hrlt := r.isLt
  omega

/-- Every polynomial within the signed degree bound has zero coefficient
at an index beyond that bound. Source: 09-subdivision.tex:433–477. -/
theorem outer_numerator_coeff_eq_zero_reg {n : ℕ} (h : max M q < n + 1)
    {N : Polynomial ℝ} (hN : N.natDegree ≤ max M q) : N.coeff (n + 1) = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (hN.trans_lt h)

theorem RationalScalarData.signedNear_outer_coeff_eq_zero_reg (R : RationalScalarData P M q)
    (center : ClockBandCenter a) (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {n : ℕ} (h : max M q < n + 1) (v : Space (a + 1)) :
    ((R.signedNear center η hσ).numerator v).coeff (n + 1) = 0 :=
  outer_numerator_coeff_eq_zero_reg h ((R.signedNear center η hσ).numerator_degree v)

/-- A degree below the outer index remains zero after normalization.
Source: 09-subdivision.tex:433–477,540–561. -/
theorem RationalDiskData.normalized_outer_coeff_eq_zero_reg
    {R : RationalScalarData P M q} {ρ : ℝ} (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    {n : ℕ} (h : M < n + 1) (v : Space (a + 1)) :
    ((D.normalizedData hN).numerator v).coeff (n + 1) = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt
    (((D.normalizedData hN).numerator_degree v).trans_lt h)

/-- No nonempty chart keeps a nonzero outer coefficient past the degree.
Source: 09-subdivision.tex:540–561. -/
theorem RationalDiskData.no_nonempty_outer_leading_chart_reg
    {R : RationalScalarData P M q} {ρ : ℝ} (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    {n : ℕ} (h : M < n + 1) {S : ScalarIdentityPiece A}
    (hne : ∃ x, x ∈ S.region) :
    ¬ ∀ x ∈ S.region,
      ((D.normalizedData hN).numerator (clockBasePoint P x)).coeff (n + 1) ≠ 0 := by
  intro hall
  obtain ⟨x, hx⟩ := hne
  exact hall x hx (D.normalized_outer_coeff_eq_zero_reg hN h (clockBasePoint P x))

/-- A signed-near disk of degree `max M q` has the same empty outer chart.
Source: 09-subdivision.tex:540–561. -/
theorem RationalDiskData.signedNear_no_nonempty_outer_leading_chart_reg
    {R : RationalScalarData P M q} {ρ : ℝ} (D : RationalDiskData R ρ)
    (C : ClockBandCenter a) (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hbase : C.base ⊆ D.base)
    (hcenter : ∀ v ∈ C.base, |C.center v| < ρ) (hη : η ≤ ρ / 4)
    (hN : ∀ x ∈ (signedNearCenterPiece P C η hσ).region,
      (R.signedNear C η hσ).numerator
        (clockBasePoint (signedNearCenterPiece P C η hσ) x) ≠ 0)
    {n : ℕ} (h : max M q < n + 1) {S : ScalarIdentityPiece A}
    (hne : ∃ x, x ∈ S.region) :
    ¬ ∀ x ∈ S.region,
      (((D.signedNear C η hσ hbase hcenter hη).normalizedData hN).numerator
        (clockBasePoint (signedNearCenterPiece P C η hσ) x)).coeff (n + 1) ≠ 0 :=
  (D.signedNear C η hσ hbase hcenter hη).no_nonempty_outer_leading_chart_reg hN h hne

/-- Restriction does not change the signed-near numerator or denominator.
Source: 09-subdivision.tex:407–419. -/
theorem RationalScalarData.signedNear_restrictTo_numerator_eq_reg
    {Q : ScalarIdentityPiece A} (R : RationalScalarData P M q)
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (center : ClockBandCenter a) (η : ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v : Space (a + 1)) :
    ((R.restrictTo hsub hcoord hscalar).signedNear center η hσ).numerator v =
      (R.signedNear center η hσ).numerator v := by
  rw [((R.restrictTo hsub hcoord hscalar).signedNear_polynomials center η hσ v).1,
    (R.signedNear_polynomials center η hσ v).1]
  simp only [RationalScalarData.restrictTo]

theorem RationalScalarData.signedNear_restrictTo_denominator_eq_reg
    {Q : ScalarIdentityPiece A} (R : RationalScalarData P M q)
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (center : ClockBandCenter a) (η : ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v : Space (a + 1)) :
    ((R.restrictTo hsub hcoord hscalar).signedNear center η hσ).denominator v =
      (R.signedNear center η hσ).denominator v := by
  rw [((R.restrictTo hsub hcoord hscalar).signedNear_polynomials center η hσ v).2,
    (R.signedNear_polynomials center η hσ v).2]
  simp only [RationalScalarData.restrictTo]

theorem RationalScalarData.signedNear_restrictTo_normalizedNumerator_eq_reg
    {Q : ScalarIdentityPiece A} (R : RationalScalarData P M q)
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (center : ClockBandCenter a) (η : ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v : Space (a + 1)) :
    normalizedRationalNumerator (max M q)
        (((R.restrictTo hsub hcoord hscalar).signedNear center η hσ).numerator v)
        (((R.restrictTo hsub hcoord hscalar).signedNear center η hσ).denominator v) =
      normalizedRationalNumerator (max M q)
        ((R.signedNear center η hσ).numerator v)
        ((R.signedNear center η hσ).denominator v) := by
  rw [R.signedNear_restrictTo_numerator_eq_reg hsub hcoord hscalar center η hσ v,
    R.signedNear_restrictTo_denominator_eq_reg hsub hcoord hscalar center η hσ v]

/-- Weighted outer coefficient bounds are the mixed profile ratios once
the selected index is the outer monomial. Source: 09-subdivision.tex:433–477. -/
theorem actualCoefficientMixedRatios_of_outer_index_reg {n : ℕ}
    (R : ScaledRationalScalarData P M q) (r : Fin (M + 1)) (hr : r.val = n + 1)
    {x : Space (a + 2)} (hu : 0 < (P.coordinate x).2)
    (hzero : (R.denominator (clockBasePoint P x)).coeff 0 = 1) {μ : ℝ}
    (hnum : ∀ k, k ≠ n + 1 →
      |(R.numerator (clockBasePoint P x)).coeff k /
          (R.numerator (clockBasePoint P x)).coeff (n + 1)| *
        (P.coordinate x).2 ^ k / (P.coordinate x).2 ^ (n + 1) < μ)
    (hden : ∀ k, 0 < k → k ≤ q →
      |(R.denominator (clockBasePoint P x)).coeff k| * (P.coordinate x).2 ^ k < μ) :
    ∀ k, |actualCoefficientMixedRatios R r x k| < μ := by
  refine actualCoefficientMixedRatios_small_reg R r hu hzero ?_ hden
  intro k hk
  simpa [← hr] using hnum k (by rwa [hr] at hk)

theorem RationalScalarData.signedNear_restrictTo_normalizedDenominator_eq_reg
    {Q : ScalarIdentityPiece A} (R : RationalScalarData P M q)
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (center : ClockBandCenter a) (η : ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v : Space (a + 1)) :
    normalizedRationalDenominator
        (((R.restrictTo hsub hcoord hscalar).signedNear center η hσ).denominator v) =
      normalizedRationalDenominator
        ((R.signedNear center η hσ).denominator v) := by
  rw [R.signedNear_restrictTo_denominator_eq_reg hsub hcoord hscalar center η hσ v]

/-- The same coordinates give the same signed near-center chart. -/
theorem signedNearCenterPiece_coordinate_of_coordinate_eq_reg
    {Q : ScalarIdentityPiece A} (hcoord : Q.coordinate = P.coordinate)
    (C : ClockBandCenter a) (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (x : Space (a + 2)) :
    (signedNearCenterPiece Q C η hσ).coordinate x =
      (signedNearCenterPiece P C η hσ).coordinate x := by
  rw [signedNearCenterPiece_coordinate, signedNearCenterPiece_coordinate, hcoord,
    clockBasePoint_eq_of_coordinate_eq hcoord]

/-- Restriction does not move the signed near-center base point. -/
theorem signedNearCenterPiece_clockBasePoint_of_coordinate_eq_reg
    {Q : ScalarIdentityPiece A} (hcoord : Q.coordinate = P.coordinate)
    (C : ClockBandCenter a) (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    clockBasePoint (signedNearCenterPiece Q C η hσ) =
      clockBasePoint (signedNearCenterPiece P C η hσ) := by
  rw [signedNearCenterPiece_clockBasePoint, signedNearCenterPiece_clockBasePoint,
    clockBasePoint_eq_of_coordinate_eq hcoord]

/-- A signed near-center point keeps its clock base in the center band.
Source: 09-subdivision.tex:403–419. -/
theorem signedNearCenterPiece_clockBase_mem_reg
    (P : ScalarIdentityPiece A) (C : ClockBandCenter a) (η : ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {x : Space (a + 2)} (hx : x ∈ (signedNearCenterPiece P C η hσ).region) :
    clockBasePoint (signedNearCenterPiece P C η hσ) x ∈ C.base := by
  have hnear : x ∈ (nearCenterClockPiece P C η).region :=
    (clockBandDomain (nearCenterClockPiece P C η) C σ).subset hx
  have hmem := (nearCenterClockPiece_mem P C η x).mp hnear
  rw [signedNearCenterPiece_clockBasePoint]
  exact hmem.2.1

/-- Displacement at most `ρ / 4` puts the translated state inside the
pole-free ball of the canonical disk of radius `ρ / 4`.
Source: 09-subdivision.tex:403–419,566–573. -/
theorem signedNearCenterPiece_canonical_state_bounds_reg
    (P : ScalarIdentityPiece A) (C : ClockBandCenter a) (η : ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ρ : ℝ}
    (hη : η ≤ ρ / 4) (hρ : 0 < ρ)
    {x : Space (a + 2)} (hx : x ∈ (signedNearCenterPiece P C η hσ).region) :
    0 < ((signedNearCenterPiece P C η hσ).coordinate x).2 ∧
      ((signedNearCenterPiece P C η hσ).coordinate x).2 < 2 * (ρ / 4) := by
  have hb := signedNearCenterPiece_state_bounds P C η hσ hx
  refine ⟨hb.1, ?_⟩
  have hst : ((signedNearCenterPiece P C η hσ).coordinate x).2 < ρ / 4 :=
    (lt_of_le_of_lt (le_abs_self _) hb.2).trans_le hη
  exact lt_of_lt_of_le hst (by linarith [hρ])

/-- Outer coefficient bounds on the original signed-near normalization are
the mixed ratios of every later restricted disk at the same index.
Source: 09-subdivision.tex:407–419,433–477. -/
theorem actualCoefficientMixedRatios_of_signedNear_outer_reg
    {Q : ScalarIdentityPiece A} {n : ℕ} (R : RationalScalarData P M q)
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (center : ClockBandCenter a) (η : ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ρ₀ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear center η hσ) ρ₀)
    (hN : ∀ x ∈ (signedNearCenterPiece Q center η hσ).region,
      ((R.restrictTo hsub hcoord hscalar).signedNear center η hσ).numerator
        (clockBasePoint (signedNearCenterPiece Q center η hσ) x) ≠ 0)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1) {x : Space (a + 2)}
    (hx : x ∈ (signedNearCenterPiece Q center η hσ).region) {μ : ℝ}
    (hnum : ∀ k, k ≠ n + 1 →
      |(normalizedRationalNumerator (max M q)
          ((R.signedNear center η hσ).numerator
            (clockBasePoint (signedNearCenterPiece Q center η hσ) x))
          ((R.signedNear center η hσ).denominator
            (clockBasePoint (signedNearCenterPiece Q center η hσ) x))).coeff k /
        (normalizedRationalNumerator (max M q)
          ((R.signedNear center η hσ).numerator
            (clockBasePoint (signedNearCenterPiece Q center η hσ) x))
          ((R.signedNear center η hσ).denominator
            (clockBasePoint (signedNearCenterPiece Q center η hσ) x))).coeff (n + 1)| *
        ((signedNearCenterPiece Q center η hσ).coordinate x).2 ^ k /
          ((signedNearCenterPiece Q center η hσ).coordinate x).2 ^ (n + 1) < μ)
    (hden : ∀ k, 0 < k → k ≤ q →
      |(normalizedRationalDenominator
          ((R.signedNear center η hσ).denominator
            (clockBasePoint (signedNearCenterPiece Q center η hσ) x))).coeff k| *
        ((signedNearCenterPiece Q center η hσ).coordinate x).2 ^ k < μ) :
    ∀ k, |actualCoefficientMixedRatios (D.normalizedData hN) r x k| < μ := by
  let L := signedNearCenterPiece Q center η hσ
  let v := clockBasePoint L x
  let u := (L.coordinate x).2
  let N0 := normalizedRationalNumerator (max M q)
    ((R.signedNear center η hσ).numerator v) ((R.signedNear center η hσ).denominator v)
  let D0 := normalizedRationalDenominator ((R.signedNear center η hσ).denominator v)
  have hu : 0 < u := (signedNearCenterPiece_state_bounds Q center η hσ hx).1
  have hNv : (D.normalizedData hN).numerator v = N0 := by
    change normalizedRationalNumerator (max M q)
        (((R.restrictTo hsub hcoord hscalar).signedNear center η hσ).numerator v)
        (((R.restrictTo hsub hcoord hscalar).signedNear center η hσ).denominator v) = N0
    exact R.signedNear_restrictTo_normalizedNumerator_eq_reg hsub hcoord hscalar center η hσ v
  have hDv : (D.normalizedData hN).denominator v = D0 := by
    change normalizedRationalDenominator
        (((R.restrictTo hsub hcoord hscalar).signedNear center η hσ).denominator v) = D0
    exact R.signedNear_restrictTo_normalizedDenominator_eq_reg hsub hcoord hscalar center η hσ v
  have hzero : ((D.normalizedData hN).denominator v).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact normalizedRationalDenominator_center _
      (D.denominator_center_ne (D.base_actual x hx))
  have hnum' : ∀ k, k ≠ n + 1 →
      |((D.normalizedData hN).numerator v).coeff k /
          ((D.normalizedData hN).numerator v).coeff (n + 1)| * u ^ k / u ^ (n + 1) < μ := by
    intro k hk
    rw [hNv]
    exact hnum k hk
  have hden' : ∀ k, 0 < k → k ≤ q →
      |((D.normalizedData hN).denominator v).coeff k| * u ^ k < μ := by
    intro k hk hkq
    rw [hDv]
    exact hden k hk hkq
  exact actualCoefficientMixedRatios_of_outer_index_reg (D.normalizedData hN) r hr hu hzero hnum' hden'

/-- Outer bounds read on the original signed-near disk are the mixed
ratios of the later restricted disk at the same index.
Source: 09-subdivision.tex:407–419,433–477. -/
theorem actualCoefficientMixedRatios_of_signedNear_disk_reg
    {Q : ScalarIdentityPiece A} {n : ℕ} (R : RationalScalarData P M q)
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (center : ClockBandCenter a) (η : ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ρ' ρ₀ : ℝ}
    (D' : RationalDiskData (R.signedNear center η hσ) ρ')
    (hN' : ∀ x ∈ (signedNearCenterPiece P center η hσ).region,
      (R.signedNear center η hσ).numerator
        (clockBasePoint (signedNearCenterPiece P center η hσ) x) ≠ 0)
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear center η hσ) ρ₀)
    (hN : ∀ x ∈ (signedNearCenterPiece Q center η hσ).region,
      ((R.restrictTo hsub hcoord hscalar).signedNear center η hσ).numerator
        (clockBasePoint (signedNearCenterPiece Q center η hσ) x) ≠ 0)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1) {x : Space (a + 2)}
    (hx : x ∈ (signedNearCenterPiece Q center η hσ).region) {μ : ℝ}
    (hnum : ∀ k, k ≠ n + 1 →
      |((D'.normalizedData hN').numerator
          (clockBasePoint (signedNearCenterPiece P center η hσ) x)).coeff k /
        ((D'.normalizedData hN').numerator
          (clockBasePoint (signedNearCenterPiece P center η hσ) x)).coeff (n + 1)| *
        ((signedNearCenterPiece P center η hσ).coordinate x).2 ^ k /
          ((signedNearCenterPiece P center η hσ).coordinate x).2 ^ (n + 1) < μ)
    (hden : ∀ k, 0 < k → k ≤ q →
      |((D'.normalizedData hN').denominator
          (clockBasePoint (signedNearCenterPiece P center η hσ) x)).coeff k| *
        ((signedNearCenterPiece P center η hσ).coordinate x).2 ^ k < μ) :
    ∀ k, |actualCoefficientMixedRatios (D.normalizedData hN) r x k| < μ := by
  have hv : clockBasePoint (signedNearCenterPiece Q center η hσ) x =
      clockBasePoint (signedNearCenterPiece P center η hσ) x :=
    congrFun (signedNearCenterPiece_clockBasePoint_of_coordinate_eq_reg hcoord center η hσ) x
  have hu : ((signedNearCenterPiece Q center η hσ).coordinate x).2 =
      ((signedNearCenterPiece P center η hσ).coordinate x).2 :=
    congrArg Prod.snd
      (signedNearCenterPiece_coordinate_of_coordinate_eq_reg hcoord center η hσ x)
  have hnum' : ∀ k, k ≠ n + 1 →
      |(normalizedRationalNumerator (max M q)
          ((R.signedNear center η hσ).numerator
            (clockBasePoint (signedNearCenterPiece Q center η hσ) x))
          ((R.signedNear center η hσ).denominator
            (clockBasePoint (signedNearCenterPiece Q center η hσ) x))).coeff k /
        (normalizedRationalNumerator (max M q)
          ((R.signedNear center η hσ).numerator
            (clockBasePoint (signedNearCenterPiece Q center η hσ) x))
          ((R.signedNear center η hσ).denominator
            (clockBasePoint (signedNearCenterPiece Q center η hσ) x))).coeff (n + 1)| *
        ((signedNearCenterPiece Q center η hσ).coordinate x).2 ^ k /
          ((signedNearCenterPiece Q center η hσ).coordinate x).2 ^ (n + 1) < μ := by
    intro k hk
    have hgoal := hnum k hk
    rw [← hv, ← hu] at hgoal
    have hNv : (D'.normalizedData hN').numerator
        (clockBasePoint (signedNearCenterPiece Q center η hσ) x) =
        normalizedRationalNumerator (max M q)
          ((R.signedNear center η hσ).numerator
            (clockBasePoint (signedNearCenterPiece Q center η hσ) x))
          ((R.signedNear center η hσ).denominator
            (clockBasePoint (signedNearCenterPiece Q center η hσ) x)) := rfl
    rw [hNv] at hgoal
    exact hgoal
  have hden' : ∀ k, 0 < k → k ≤ q →
      |(normalizedRationalDenominator
          ((R.signedNear center η hσ).denominator
            (clockBasePoint (signedNearCenterPiece Q center η hσ) x))).coeff k| *
        ((signedNearCenterPiece Q center η hσ).coordinate x).2 ^ k < μ := by
    intro k hk hkq
    have hgoal := hden k hk hkq
    rw [← hv, ← hu] at hgoal
    have hDv : (D'.normalizedData hN').denominator
        (clockBasePoint (signedNearCenterPiece Q center η hσ) x) =
        normalizedRationalDenominator
          ((R.signedNear center η hσ).denominator
            (clockBasePoint (signedNearCenterPiece Q center η hσ) x)) := rfl
    rw [hDv] at hgoal
    exact hgoal
  exact actualCoefficientMixedRatios_of_signedNear_outer_reg R hsub hcoord hscalar center η hσ
    D hN r hr hx hnum' hden'

variable {m n : ℕ} {Q : ScalarIdentityPiece A} {B : UniformBoxForm P} {θ : ℝ}
    {C : RegularCriticalBranch P B n θ} {R : RationalScalarData P M q}
    {earlier : Fin m → Space (a + 1) → ℝ} {ρ : ℝ}

/-- The original cell fixes one ratio tolerance. Outer monomial margins
for that tolerance, and the comparison of later actual profiles with it,
are both chosen before any child disk.
Source: 09-subdivision.tex:433–477,563–571. -/
theorem FullCriticalPreparation.exists_precut_outer_margins_reg
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (c : OpenClockCell F.partition) (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ μ α δ : ℝ, 0 < μ ∧ 0 < α ∧ α ≤ 1 ∧ 0 < δ ∧ δ < min ρ B.radius / 4 ∧ δ ≤ 1 ∧
      (∀ (ν : ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (ρ' : ℝ)
        (D' : RationalDiskData (R.signedNear C.center ν hσ) ρ')
        (hN' : ∀ x ∈ (signedNearCenterPiece P C.center ν hσ).region,
          (R.signedNear C.center ν hσ).numerator
            (clockBasePoint (signedNearCenterPiece P C.center ν hσ) x) ≠ 0)
        (v : Space (a + 1)), v ∈ C.center.base → v ∈ D'.base →
        (∀ k ≤ q, |((D'.normalizedData hN').denominator v).coeff k| ≤ K) →
        ∀ r : ℝ, 0 < r → r < δ → r < 2 * ρ' → C.radius v ≤ α * r / 2 →
          let N := (D'.normalizedData hN').numerator v
          let Q := (D'.normalizedData hN').denominator v
          N.coeff (n + 1) ≠ 0 ∧
            (∀ k, k ≠ n + 1 → |N.coeff k / N.coeff (n + 1)| * r ^ k / r ^ (n + 1) < μ) ∧
            ∀ k, 0 < k → k ≤ q → |Q.coeff k| * r ^ k < μ) ∧
      ∀ (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
        (hscalar : Q.scalar = P.scalar) (η₀ : ℝ) (b : Bool) {ρ₀ : ℝ}
        (D₀ : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
          (stateSign_sign b)) ρ₀)
        (hN₀ : ∀ x ∈ (signedNearCenterPiece Q C.center η₀ (stateSign_sign b)).region,
          ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
            (stateSign_sign b)).numerator
            (clockBasePoint (signedNearCenterPiece Q C.center η₀ (stateSign_sign b)) x) ≠ 0)
        (r : Fin (max M q + 1)) (x : Space (a + 2)),
        x ∈ preparedClockRegion (signedNearCenterPiece Q C.center η₀ (stateSign_sign b))
          (F.partition.cell c.val) →
        (∀ k, |actualCoefficientMixedRatios (D₀.normalizedData hN₀) r x k| < μ) →
        ∀ k, |(preparedCoefficientMixedProfiles (D₀.normalizedData hN₀)
          (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D₀ hN₀ c.val) r).value
            (fun j => x (Fin.castAdd 2 j))
            ((preparedClockPiece (signedNearCenterPiece Q C.center η₀ (stateSign_sign b))
              (F.partition.definableCell c.val) c.property
              (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D₀ hN₀ c.val)).coordinate
                x).1
            ((signedNearCenterPiece Q C.center η₀ (stateSign_sign b)).coordinate x).2 k| < ε := by
  obtain ⟨μ, hμ, hprofile⟩ := F.exists_precut_mixed_profile_tolerance c hε
  obtain ⟨α, δ, hα, hαone, hδ, hδroom, hδone, hratios⟩ :=
    C.exists_signed_outer_coefficient_ratios D hN hroom hK hμ
  exact ⟨μ, α, δ, hμ, hα, hαone, hδ, hδroom, hδone, hratios, hprofile⟩

#print axioms no_outer_degree_index_reg
#print axioms outer_numerator_coeff_eq_zero_reg
#print axioms RationalScalarData.signedNear_outer_coeff_eq_zero_reg
#print axioms RationalDiskData.normalized_outer_coeff_eq_zero_reg
#print axioms RationalDiskData.no_nonempty_outer_leading_chart_reg
#print axioms RationalDiskData.signedNear_no_nonempty_outer_leading_chart_reg
#print axioms RationalScalarData.signedNear_restrictTo_numerator_eq_reg
#print axioms RationalScalarData.signedNear_restrictTo_denominator_eq_reg
#print axioms RationalScalarData.signedNear_restrictTo_normalizedNumerator_eq_reg
#print axioms RationalScalarData.signedNear_restrictTo_normalizedDenominator_eq_reg
#print axioms signedNearCenterPiece_coordinate_of_coordinate_eq_reg
#print axioms signedNearCenterPiece_clockBasePoint_of_coordinate_eq_reg
#print axioms signedNearCenterPiece_clockBase_mem_reg
#print axioms signedNearCenterPiece_canonical_state_bounds_reg
#print axioms actualCoefficientMixedRatios_of_signedNear_outer_reg
#print axioms actualCoefficientMixedRatios_of_signedNear_disk_reg
#print axioms actualCoefficientMixedRatios_of_outer_index_reg
#print axioms FullCriticalPreparation.exists_precut_outer_margins_reg

end Hilbert16.ScalarSubdivision
