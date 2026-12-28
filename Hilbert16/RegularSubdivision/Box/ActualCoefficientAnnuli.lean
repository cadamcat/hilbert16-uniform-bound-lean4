import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.CoefficientAnnulusCoverage
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientMonomialIdentity
import Hilbert16.ScalarSubdivision.CoefficientProfileBounds
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.NormalizedNumerator
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactInput
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Complete annuli from actual weighted coefficient ratios -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular RegAnn)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))}

theorem actualCoefficientMixedRatios_small_reg (R : ScaledRationalScalarData P M q)
    (r : Fin (M + 1)) {x : Space (a + 2)} (hu : 0 < (P.coordinate x).2)
    (hzero : (R.denominator (clockBasePoint P x)).coeff 0 = 1) {μ : ℝ}
    (hnum : ∀ k, k ≠ r.val →
      |(R.numerator (clockBasePoint P x)).coeff k / (R.numerator (clockBasePoint P x)).coeff r.val| *
        (P.coordinate x).2 ^ k / (P.coordinate x).2 ^ r.val < μ)
    (hden : ∀ k, 0 < k → k ≤ q →
      |(R.denominator (clockBasePoint P x)).coeff k| * (P.coordinate x).2 ^ k < μ) :
    ∀ k, |actualCoefficientMixedRatios R r x k| < μ := by
  intro k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [actualCoefficientMixedRatios, Fin.append_left, abs_numeratorRatio_weighted _ _ _ hu]
    exact hnum _ (fun heq => nonleadingIndex_ne r k (Fin.ext heq))
  · simp only [actualCoefficientMixedRatios, Fin.append_right, abs_numeratorRatio_weighted _ _ _ hu,
      Fin.val_zero, hzero, div_one, pow_zero]
    apply hden
    · apply Nat.pos_of_ne_zero
      intro heq
      exact nonleadingIndex_ne (0 : Fin (q + 1)) k (Fin.ext heq)
    · exact Nat.le_of_lt_succ (nonleadingIndex (0 : Fin (q + 1)) k).isLt

/-- Actual coefficient-ratio estimates suffice for a complete finite
annulus subdivision. All pure-time arguments are handled by contact bins,
and every original scale and clock unit remains in the exact identity.
Source: 09-subdivision.tex:130–146,243–261,467–477. -/
theorem preparedCoefficient_annuli_of_actual_ratios_reg (R : ScaledRationalScalarData P M q)
    (hV : GloballySubanalytic V) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V R.preparationData) (E : RealComplexStrongUnits Q.unit)
    (r : Fin (M + 1)) (hlin : (r.val : ℤ) = 1 → preparedCoefficientClockPower R Q r ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ S : ScalarIdentityPiece A,
      S.region ⊆ (preparedClockPiece P hV hopen Q).region →
      S.coordinate = (preparedClockPiece P hV hopen Q).coordinate →
      S.scalar = (preparedClockPiece P hV hopen Q).scalar →
      (∀ x ∈ S.region, 0 < (P.coordinate x).2) →
      (∀ x ∈ S.region, (R.numerator (clockBasePoint P x)).coeff r.val ≠ 0) →
      (∀ x ∈ S.region, (R.denominator (clockBasePoint P x)).coeff 0 = 1) →
      (∀ x ∈ S.region, ∀ k, k ≠ r.val →
        |(R.numerator (clockBasePoint P x)).coeff k / (R.numerator (clockBasePoint P x)).coeff r.val| *
          (P.coordinate x).2 ^ k / (P.coordinate x).2 ^ r.val < μ) →
      (∀ x ∈ S.region, ∀ k, 0 < k → k ≤ q →
        |(R.denominator (clockBasePoint P x)).coeff k| * (P.coordinate x).2 ^ k < μ) →
      ∃ D : ScalarPieceSubdivision S, ∀ k, RegAnn (D.piece k) ε := by
  obtain ⟨δ, hδ, _, hresponse⟩ := preparedCoefficient_complete_annulus_subdivision_reg R hV hopen Q E r hlin hε
  obtain ⟨μ, hμ, hsmall⟩ := preparedCoefficientMixedProfiles_small R hV hopen Q hδ
  refine ⟨μ, hμ, fun S hsub hcoord hscalar hpos hN hzero hnum hden => ?_⟩
  apply hresponse S hsub hcoord hscalar hpos hN
  · intro x hx
    rw [hzero x hx]
    norm_num
  · intro x hx k
    have h := hsmall r x (hsub hx)
      (actualCoefficientMixedRatios_small_reg R r (hpos x hx) (hzero x hx) (hnum x hx) (hden x hx)) k
    simpa only [hcoord] using h

#print axioms actualCoefficientMixedRatios_small_reg
#print axioms preparedCoefficient_annuli_of_actual_ratios_reg

end Hilbert16.ScalarSubdivision
