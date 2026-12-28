import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Full signed normalized preparation data independent of state cutoffs -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

def normalizedPolynomialPreparationData {a : ℕ} (M q : ℕ)
    (N D : Space (a + 1) → Polynomial ℝ) :
    Fin ((((M + 1) + (q + 1)) + 1) + 1) → Space (a + 1) → ℝ :=
  Fin.snoc (Fin.snoc (fun k v => Fin.append
    (fun j : Fin (M + 1) => (normalizedRationalNumerator M (N v) (D v)).coeff j.val)
    (fun j : Fin (q + 1) => (normalizedRationalDenominator (D v)).coeff j.val) k)
    (fun v => rationalCoefficientScale M (N v) (D v))) (fun v => v (Fin.last a))

theorem normalizedPolynomialPreparationData_definable {a M q : ℕ}
    {V : Set (Space (a + 1))} (hV : GloballySubanalytic V)
    {N D : Space (a + 1) → Polynomial ℝ}
    (hN : DefinablePolynomialFamily V N) (hD : DefinablePolynomialFamily V D)
    (k : Fin ((((M + 1) + (q + 1)) + 1) + 1)) :
    GloballySubanalyticOn V (normalizedPolynomialPreparationData M q N D k) := by
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simpa only [normalizedPolynomialPreparationData, Fin.snoc_last, MvPolynomial.eval_X] using
      globallySubanalytic_polynomialGraphOn hV (MvPolynomial.X (Fin.last a))
  · refine Fin.lastCases ?_ (fun k => ?_) k
    · simpa only [normalizedPolynomialPreparationData, Fin.snoc_castSucc, Fin.snoc_last] using
        rationalCoefficientScale_definable hV hN hD M
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · simpa only [normalizedPolynomialPreparationData, Fin.snoc_castSucc, Fin.append_left] using
          normalizedRationalNumerator_definable hV hN hD M j.val
      · simpa only [normalizedPolynomialPreparationData, Fin.snoc_castSucc, Fin.append_right,
          normalizedRationalDenominator] using
          centerNormalizedPolynomial_definable hV hD hD j.val

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P Q : ScalarIdentityPiece A}

theorem RationalDiskData.normalized_preparationData_eq {R : RationalScalarData P M q} {ρ : ℝ}
    (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0) :
    (D.normalizedData hN).preparationData =
      normalizedPolynomialPreparationData M q R.numerator R.denominator := rfl

abbrev signedNormalizationCount (M q : ℕ) : ℕ :=
  ((((max M q + 1) + (q + 1)) + 1) + 1)

/-- These full-branch coefficient, scale and old-clock functions are
defined before any signed displacement restriction.
Source: 09-subdivision.tex:407–419,433–470. -/
def RationalScalarData.signedNormalizedPreparationData (R : RationalScalarData P M q)
    (C : ClockBandCenter a) (σ : ℝ) :
    Fin (signedNormalizationCount M q) → Space (a + 1) → ℝ :=
  normalizedPolynomialPreparationData (max M q) q
    (fun v => translatedNumerator (R.numerator v) (R.denominator v) (C.center v) σ
      (v (Fin.last a)) (deriv (C.value (Fin.init v)) (v (Fin.last a))))
    (fun v => translatedPolynomial (R.denominator v) (C.center v) σ)

theorem RationalScalarData.signedNormalizedPreparationData_eq (R : RationalScalarData P M q)
    (C : ClockBandCenter a) (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    R.signedNormalizedPreparationData C σ = normalizedPolynomialPreparationData (max M q) q
      (R.signedNear C η hσ).numerator (R.signedNear C η hσ).denominator := by
  unfold RationalScalarData.signedNormalizedPreparationData
  congr 1
  · funext v
    exact (R.signedNear_polynomials C η hσ v).1.symm
  · funext v
    exact (R.signedNear_polynomials C η hσ v).2.symm

theorem RationalScalarData.signedNormalizedPreparationData_definable
    (R : RationalScalarData P M q) (C : ClockBandCenter a)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hR : R.DefinableOn C.base)
    (k : Fin (signedNormalizationCount M q)) :
    GloballySubanalyticOn C.base (R.signedNormalizedPreparationData C σ k) := by
  rw [R.signedNormalizedPreparationData_eq C 0 hσ]
  have hs := R.signedNear_definable C 0 hσ hR
  exact normalizedPolynomialPreparationData_definable C.base_definable hs.1 hs.2 k

theorem RationalScalarData.signedNormalizedPreparationData_restrictTo
    (R : RationalScalarData P M q) (C : ClockBandCenter a) (σ : ℝ)
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) :
    (R.restrictTo hsub hcoord hscalar).signedNormalizedPreparationData C σ =
      R.signedNormalizedPreparationData C σ := rfl

/-- Every later actual signed disk has exactly the same full normalized
preparation data, regardless of its displacement cutoff.
Source: 09-subdivision.tex:433–470,566–573. -/
theorem RationalDiskData.signed_normalized_preparationData_eq
    (R : RationalScalarData P M q) (C : ClockBandCenter a) (η : ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ρ : ℝ}
    (D : RationalDiskData (R.signedNear C η hσ) ρ)
    (hN : ∀ x ∈ (signedNearCenterPiece P C η hσ).region,
      (R.signedNear C η hσ).numerator (clockBasePoint (signedNearCenterPiece P C η hσ) x) ≠ 0) :
    (D.normalizedData hN).preparationData = R.signedNormalizedPreparationData C σ := by
  rw [D.normalized_preparationData_eq, R.signedNormalizedPreparationData_eq C η hσ]

#print axioms normalizedPolynomialPreparationData_definable
#print axioms RationalDiskData.normalized_preparationData_eq
#print axioms RationalScalarData.signedNormalizedPreparationData_eq
#print axioms RationalScalarData.signedNormalizedPreparationData_definable
#print axioms RationalScalarData.signedNormalizedPreparationData_restrictTo
#print axioms RationalDiskData.signed_normalized_preparationData_eq

end Hilbert16.ScalarSubdivision
