import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.AnnulusRoomSubdivision
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientAmplitude
import Hilbert16.ScalarSubdivision.CoefficientMonomialIdentity
import Hilbert16.ScalarSubdivision.CoefficientProfileRegularity
import Hilbert16.ScalarSubdivision.CoefficientRationalCorrection
import Hilbert16.ScalarSubdivision.CoefficientScalarFactors
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalProfileData
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SplitAnalyticField
import Hilbert16.ScalarSubdivision.StateIndependentFactor
/-! # Actual annulus subdivisions from prepared coefficient corrections -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular RegAnn)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic GloballySubanalyticOn)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))}

/-- The fixed normalized coefficient preparation gives actual annuli on
every later small-profile subpiece. Joint analytic factor rooms and their
tolerance are fixed before the physical subpiece is selected. All scale,
denominator and old-clock units remain in the exact scalar identity.
Source: 09-subdivision.tex:384–401,433–470,467–477. -/
theorem preparedCoefficient_annulus_subdivision_reg (R : ScaledRationalScalarData P M q)
    (hV : GloballySubanalytic V) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V R.preparationData) (E : RealComplexStrongUnits Q.unit)
    (r : Fin (M + 1)) (hlin : (r.val : ℤ) = 1 → preparedCoefficientClockPower R Q r ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ S : ScalarIdentityPiece A,
      S.region ⊆ (preparedClockPiece P hV hopen Q).region →
      S.coordinate = (preparedClockPiece P hV hopen Q).coordinate →
      S.scalar = (preparedClockPiece P hV hopen Q).scalar →
      (∀ x ∈ S.region, 0 < (P.coordinate x).2) →
      (∀ x ∈ S.region, (R.numerator (clockBasePoint P x)).coeff r.val ≠ 0) →
      (∀ x ∈ S.region, (R.denominator (clockBasePoint P x)).coeff 0 ≠ 0) →
      (∀ x ∈ S.region, ‖(preparedCoefficientCorrectionProfiles R Q r).value
        (fun j => x (Fin.castAdd 2 j)) (S.coordinate x).1 (S.coordinate x).2‖ < δ) →
      ∃ D : ScalarPieceSubdivision S, ∀ k, RegAnn (D.piece k) ε := by
  let ordinary := ordinaryPureData Q.argumentCoefficient Q.argumentExponent
  let X := preparedCoefficientCorrectionProfiles R Q r
  let T := preparedClockPiece P hV hopen Q
  obtain ⟨baseline, δ, hδ, hδε, count, factors, hfactors, hbaseline, hnorm, hprofile, hvalue, hsmall⟩ :=
    exists_coefficientScalarFactors E (scaledCoefficientCorrectionData M q r) Q.argumentExponent
      ordinary (fun k => (X.statePower k : ℝ)) hε
  refine ⟨δ, hδ, hδε, fun S hsub hcoord hscalar hstate hN hD hX => ?_⟩
  have hordinary (k) : GloballySubanalyticOn S.region
      (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k) :=
    globallySubanalyticOn_mono
      (preparedParameterDatum_definable P hV (preparedCoefficientOrdinary_definable R Q k))
      S.region_definable hsub
  have hcoeff (k) : GloballySubanalyticOn S.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))) :=
    globallySubanalyticOn_mono
      (preparedParameterDatum_definable P hV (preparedCoefficientProfiles_definable R Q r k))
      S.region_definable hsub
  have hcube (x : Space (a + 2)) (hx : x ∈ S.region) :
      ordinary (fun j => x (Fin.castAdd 2 j)) ∈ Hilbert16.Preparation.argumentCube Q.argumentCount :=
    preparedCoefficientOrdinary_cube R hV hopen Q (hsub hx)
  apply exists_annulusRoom_subdivision_reg S ε ordinary X
    (fun x hx => by rw [hcoord]; exact hstate x hx) hordinary hcoeff factors hfactors
    (fun p => preparedCoefficientAmplitude R Q r p * baseline p)
    (preparedCoefficientClockPower R Q r) r.val hlin
    (fun x hx => mul_ne_zero (preparedCoefficientAmplitude_nonzero R Q r (hsub hx) (hN x hx) (hD x hx))
      (hbaseline _ (hcube x hx))) hnorm hprofile
  · intro k x hx
    let p : Space a := fun j => x (Fin.castAdd 2 j)
    let τ := (T.coordinate x).1
    let u := (P.coordinate x).2
    have harg : splitArgumentMap Q.argumentExponent
        (complexify (Fin.append (ordinary p) (X.value p τ u))) =
        complexify (preparedCoefficientCorrectionInput R Q r p τ u) :=
      (splitArgumentMap_complexify Q.argumentExponent _).trans
        (congrArg complexify (preparedCoefficientCorrectionInput_split R Q r p τ u))
    have hf := (congrArg (fun z => (coefficientRationalFunction E (scaledCoefficientCorrectionData M q r) z).re)
      harg).symm.trans (hvalue k p (X.value p τ u) (hcube x hx))
    have hid := preparedCoefficientMonomial_scalar_identity R hV hopen Q E r (hsub hx)
      (ne_of_gt (hstate x hx)) (hN x hx) (hD x hx)
    have htotal := hid.trans (congrArg (fun z => preparedCoefficientAmplitude R Q r p *
      Real.rpow τ (preparedCoefficientClockPower R Q r : ℝ) * u ^ r.val * z) hf)
    dsimp only
    rw [hscalar, hcoord]
    exact htotal.trans (by
      change preparedCoefficientAmplitude R Q r p *
        Real.rpow τ (preparedCoefficientClockPower R Q r : ℝ) * u ^ r.val *
          (baseline p * (factors k).value p (X.value p τ u) 0) =
        (preparedCoefficientAmplitude R Q r p * baseline p) *
          Real.rpow τ (preparedCoefficientClockPower R Q r : ℝ) * u ^ (r.val : ℤ) *
            (factors k).value p (X.value p τ u) 0
      rw [zpow_natCast]
      ring)
  · intro x hx
    exact hsmall _ (hcube x hx) _ (hX x hx)

#print axioms preparedCoefficient_annulus_subdivision_reg

end Hilbert16.ScalarSubdivision
