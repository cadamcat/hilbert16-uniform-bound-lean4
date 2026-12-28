import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientRationalCorrection
import Hilbert16.ScalarSubdivision.FarLeadingFactors
import Hilbert16.ScalarSubdivision.NormalizedNumerator
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionValues
import Hilbert16.ScalarSubdivision.PreparedLeadingPrefactor
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Exact prepared scalar monomials with coefficient-based rational factors -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

theorem scaled_monomial_clock_factorization {τ : ℝ} (hτ : 0 < τ)
    (σ aL aN aD aT UL UN UD UT L lead denominator oldClock u correction : ℝ)
    (eL eN eD eT : ℚ) (m : ℤ)
    (hL : L = aL * Real.rpow τ (eL : ℝ) * UL)
    (hN : lead = aN * Real.rpow τ (eN : ℝ) * UN)
    (hD : denominator = aD * Real.rpow τ (eD : ℝ) * UD)
    (hT : oldClock = aT * Real.rpow τ (eT : ℝ) * UT) :
    σ * τ / oldClock * (L * lead / denominator) * u ^ m * correction =
      (σ * (aL * aN) / aD / aT) *
        Real.rpow τ ((1 + (eL + eN) - eD - eT : ℚ) : ℝ) * u ^ m *
          (UL * UN / UD / UT * correction) := by
  have hprod : L * lead = (aL * aN) * Real.rpow τ ((eL + eN : ℚ) : ℝ) * (UL * UN) := by
    rw [hL, hN, Rat.cast_add]
    simp only [Real.rpow_eq_pow, Real.rpow_add hτ]
    ring
  exact prepared_rational_clock_factorization hτ σ (aL * aN) aD aT (UL * UN) UD UT
    oldClock (L * lead) denominator u correction (eL + eN) eD eT m hprod hD hT

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))}

def preparedCoefficientAmplitude (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1)) (p : Space a) : ℝ :=
  Q.side * (Q.coefficient (scaledScaleSlot M q) p * Q.coefficient (scaledNumeratorSlot M q r) p) /
    Q.coefficient (scaledDenominatorSlot M q 0) p / Q.coefficient (scaledClockSlot M q) p

def preparedCoefficientClockPower (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1)) : ℚ :=
  1 + (Q.exponent (scaledScaleSlot M q) + Q.exponent (scaledNumeratorSlot M q r)) -
    Q.exponent (scaledDenominatorSlot M q 0) - Q.exponent (scaledClockSlot M q)

/-- The numerator monomial and denominator constant are factored exactly;
all zero nonleading coefficients are retained in the correction.
Source: 09-subdivision.tex:326–340,467–477. -/
theorem ScaledRationalScalarData.scalar_coefficient_factorization
    (R : ScaledRationalScalarData P M q) (r : Fin (M + 1)) {x : Space (a + 2)}
    (hx : x ∈ P.region) (hu : (P.coordinate x).2 ≠ 0)
    (hN : (R.numerator (clockBasePoint P x)).coeff r.val ≠ 0)
    (hD : (R.denominator (clockBasePoint P x)).coeff 0 ≠ 0) :
    let v := clockBasePoint P x
    let u := (P.coordinate x).2
    P.scalar (fun j => x (Fin.castAdd 2 j)) (P.coordinate x) =
      (R.scale v * (R.numerator v).coeff r.val / (R.denominator v).coeff 0) * u ^ r.val *
        ((1 + numeratorCorrection (fun k : Fin (M + 1) => (R.numerator v).coeff k.val) r u) /
          (1 + numeratorCorrection (fun k : Fin (q + 1) => (R.denominator v).coeff k.val) 0 u)) := by
  rw [R.actual x hx,
    polynomial_eval_leading_factorization _ (R.numerator_degree _) r hu hN,
    polynomial_eval_leading_factorization _ (R.denominator_degree _) 0 hu hD]
  simp only [Fin.val_zero, pow_zero, mul_one, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The actual prepared scalar is one pure monomial times a jointly
analytic coefficient correction, retaining every original clock and
normalization unit. Source: 09-subdivision.tex:384–401,407–419,467–477. -/
theorem preparedCoefficientMonomial_scalar_identity (R : ScaledRationalScalarData P M q)
    (hV : GloballySubanalytic V) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V R.preparationData) (E : RealComplexStrongUnits Q.unit)
    (r : Fin (M + 1)) {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P V)
    (hu : (P.coordinate x).2 ≠ 0)
    (hN : (R.numerator (clockBasePoint P x)).coeff r.val ≠ 0)
    (hD : (R.denominator (clockBasePoint P x)).coeff 0 ≠ 0) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let T := preparedClockPiece P hV hopen Q
    let τ := (T.coordinate x).1
    let u := (P.coordinate x).2
    T.scalar p (T.coordinate x) = preparedCoefficientAmplitude R Q r p *
      Real.rpow τ (preparedCoefficientClockPower R Q r : ℝ) * u ^ r.val *
        (coefficientRationalFunction E (scaledCoefficientCorrectionData M q r)
          (complexify (preparedCoefficientCorrectionInput R Q r p τ u))).re := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let T := preparedClockPiece P hV hopen Q
  let τ := (T.coordinate x).1
  let u := (P.coordinate x).2
  let v := clockBasePoint P x
  let Y := preparationArguments Q p τ
  let cn := 1 + numeratorCorrection (fun k : Fin (M + 1) => (R.numerator v).coeff k.val) r u
  let cd := 1 + numeratorCorrection (fun k : Fin (q + 1) => (R.denominator v).coeff k.val) 0 u
  have hL : R.scale v = Q.coefficient (scaledScaleSlot M q) p *
      Real.rpow τ (Q.exponent (scaledScaleSlot M q) : ℝ) * Q.unit (scaledScaleSlot M q) Y := by
    have h := preparedClockPiece_representation P hV hopen Q (scaledScaleSlot M q) x hx
    rw [ScaledRationalScalarData.preparationData_scale] at h
    exact h
  have hT : (P.coordinate x).1 = Q.coefficient (scaledClockSlot M q) p *
      Real.rpow τ (Q.exponent (scaledClockSlot M q) : ℝ) * Q.unit (scaledClockSlot M q) Y := by
    have h := preparedClockPiece_representation P hV hopen Q (scaledClockSlot M q) x hx
    rw [ScaledRationalScalarData.preparationData_clock, clockBasePoint_eq, Fin.snoc_last] at h
    exact h
  have hfactor := scaled_monomial_clock_factorization (T.positive_clock x hx) Q.side
    (Q.coefficient (scaledScaleSlot M q) p) (Q.coefficient (scaledNumeratorSlot M q r) p)
    (Q.coefficient (scaledDenominatorSlot M q 0) p) (Q.coefficient (scaledClockSlot M q) p)
    (Q.unit (scaledScaleSlot M q) Y) (Q.unit (scaledNumeratorSlot M q r) Y)
    (Q.unit (scaledDenominatorSlot M q 0) Y) (Q.unit (scaledClockSlot M q) Y)
    (R.scale v) ((R.numerator v).coeff r.val) ((R.denominator v).coeff 0)
    (P.coordinate x).1 u (cn / cd)
    (Q.exponent (scaledScaleSlot M q)) (Q.exponent (scaledNumeratorSlot M q r))
    (Q.exponent (scaledDenominatorSlot M q 0)) (Q.exponent (scaledClockSlot M q)) r.val hL
    (preparedScaledNumerator_representation R hV hopen Q hx r)
    (preparedScaledDenominator_representation R hV hopen Q hx 0) hT
  have hvalue := congrArg Complex.re (preparedCoefficientCorrectionFunction_value R hV hopen Q E r hx)
  simp only [Complex.ofReal_re] at hvalue
  change T.scalar p (T.coordinate x) = _
  rw [preparedClockPiece_scalar_multiplier, R.scalar_coefficient_factorization r hx.1 hu hN hD]
  change Q.side * τ / (P.coordinate x).1 *
    ((R.scale v * (R.numerator v).coeff r.val / (R.denominator v).coeff 0) * u ^ r.val * (cn / cd)) = _
  rw [hvalue]
  calc
    _ = Q.side * τ / (P.coordinate x).1 *
        (R.scale v * (R.numerator v).coeff r.val / (R.denominator v).coeff 0) *
          u ^ (r.val : ℤ) * (cn / cd) := by rw [zpow_natCast]; ring
    _ = preparedCoefficientAmplitude R Q r p *
        Real.rpow τ (preparedCoefficientClockPower R Q r : ℝ) * u ^ (r.val : ℤ) *
          ((Q.unit (scaledScaleSlot M q) Y * Q.unit (scaledNumeratorSlot M q r) Y /
            Q.unit (scaledDenominatorSlot M q 0) Y / Q.unit (scaledClockSlot M q) Y) * (cn / cd)) := hfactor
    _ = _ := by
      dsimp only [preparedCoefficientAmplitude, preparedCoefficientClockPower, p, τ, T, u, Y, v, cn, cd]
      simp only [zpow_natCast]
      ring

#print axioms scaled_monomial_clock_factorization
#print axioms ScaledRationalScalarData.scalar_coefficient_factorization
#print axioms preparedCoefficientMonomial_scalar_identity

end Hilbert16.ScalarSubdivision
