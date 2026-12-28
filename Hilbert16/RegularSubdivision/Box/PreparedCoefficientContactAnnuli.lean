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
import Hilbert16.ScalarSubdivision.CoefficientContactFields
import Hilbert16.ScalarSubdivision.CoefficientMonomialIdentity
import Hilbert16.ScalarSubdivision.CoefficientRationalCorrection
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.ContactProfileRegularity
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactFactors
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactInput
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactScalar
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScalarFactorPullback
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateIndependentFactor
/-! # Actual annulus subdivisions on coefficient contact pieces -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular RegAnn)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic GloballySubanalyticOn parameterBase)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))}

/-- Every sufficiently narrow coefficient contact piece with small mixed
ratios admits actual normalized annuli. The widths and analytic rooms
precede the baseline and all later physical cuts.
Source: 09-subdivision.tex:130–146,243–261,467–477. -/
theorem preparedCoefficient_contact_annulus_subdivision_reg (R : ScaledRationalScalarData P M q)
    (hV : GloballySubanalytic V) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V R.preparationData) (E : RealComplexStrongUnits Q.unit)
    (r : Fin (M + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η μ : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < μ ∧
      ∀ (baseline : Space a → ℝ) (hbaseline : GloballySubanalyticOn (parameterBase V) baseline),
        let T := preparedClockPiece P hV hopen Q
        let C := contactClockPiece T hbaseline η
        ∀ S : ScalarIdentityPiece A,
          S.coordinate = C.coordinate → S.scalar = C.scalar → S.region ⊆ C.region →
          (∀ x ∈ S.region, 0 < (P.coordinate x).2) →
          (∀ x ∈ S.region, (R.numerator (clockBasePoint P x)).coeff r.val ≠ 0) →
          (∀ x ∈ S.region, (R.denominator (clockBasePoint P x)).coeff 0 ≠ 0) →
          (∀ x ∈ S.region, ∀ l, |(preparedCoefficientMixedProfiles R Q r).value
            (fun k => x (Fin.castAdd 2 k)) (T.coordinate x).1 (P.coordinate x).2 l| < μ) →
          ∃ D : ScalarPieceSubdivision S, ∀ k, RegAnn (D.piece k) ε := by
  let T := preparedClockPiece P hV hopen Q
  let power := preparedCoefficientClockPower R Q r
  obtain ⟨η, μ, hη, hηhalf, hμ, normalization, count, kernels, hexplicit, hn, hp, hactual⟩ :=
    exists_preparedCoefficientContactFactors R hV hopen Q E r (power : ℝ) hε
  refine ⟨η, μ, hη, hηhalf, hμ, fun baseline hbaseline S hc hs hcontact hpos hN hD hsmall => ?_⟩
  let C := contactClockPiece T hbaseline η
  let ordinary := preparedCoefficientContactBaseline R Q baseline
  let X := preparedCoefficientContactProfiles R Q r baseline
  let factors : Fin count → ScalarFactor a X.count :=
    fun k => parameterPullbackFactor (kernels k) ordinary
  have hcoordinates (x : Space (a + 2)) : S.coordinate x =
      ((T.coordinate x).1 - baseline (fun k => x (Fin.castAdd 2 k)), (P.coordinate x).2) := by
    rw [hc]
    change (1 * ((T.coordinate x).1 - baseline (fun k => x (Fin.castAdd 2 k))),
      (T.coordinate x).2) = _
    simp only [one_mul]
    rfl
  have hgeometry (x : Space (a + 2)) (hx : x ∈ S.region) :
      x ∈ T.region ∧
      0 < baseline (fun k => x (Fin.castAdd 2 k)) ∧
      baseline (fun k => x (Fin.castAdd 2 k)) < (T.coordinate x).1 ∧
      ((T.coordinate x).1 - baseline (fun k => x (Fin.castAdd 2 k))) /
        baseline (fun k => x (Fin.castAdd 2 k)) < η := by
    have hm := hcontact hx
    change x ∈ T.region ∧ _ ∧ _ ∧ _ at hm
    have ht : 0 < baseline (fun k => x (Fin.castAdd 2 k)) := by
      by_contra h
      have ht := le_of_not_gt h
      have hprod := mul_nonpos_of_nonneg_of_nonpos hη.le ht
      nlinarith [hm.2.2.1, hm.2.2.2]
    refine ⟨hm.1, ht, hm.2.2.1, (div_lt_iff₀ ht).mpr ?_⟩
    nlinarith [hm.2.2.2]
  have hparameter : ∀ x ∈ S.region, (fun k => x (Fin.castAdd 2 k)) ∈ parameterBase V := by
    intro x hx
    exact (hcontact hx).2.1
  have hbaseline' := scalarParameterFunction_definable S hbaseline hparameter
  have hnonneg := fun x hx => (hgeometry x hx).2.1.le
  have hordinary (k) : GloballySubanalyticOn S.region
      (fun x => ordinary (fun l => x (Fin.castAdd 2 l)) k) :=
    globallySubanalyticOn_mul
      (scalarParameterFunction_definable S (Q.argumentDefinable k) hparameter)
      (globallySubanalyticOn_rpow_rat hbaseline' hnonneg (Q.argumentExponent k))
  have hmixed (k : Fin (preparedCoefficientMixedProfiles R Q r).count) :
      GloballySubanalyticOn (parameterBase V) ((preparedCoefficientMixedProfiles R Q r).coefficient k) := by
    dsimp only [preparedCoefficientMixedProfiles, appendScalarProfiles,
      preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles,
      numeratorProfiles] at k ⊢
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp only [Fin.append_left, Fin.append_right]
    · exact globallySubanalyticOn_div (Q.coefficientDefinable _ ) (Q.coefficientDefinable _)
    · exact globallySubanalyticOn_div (Q.coefficientDefinable _ ) (Q.coefficientDefinable _)
  have hcoeff (k) : GloballySubanalyticOn S.region
      (fun x => X.coefficient k (fun l => x (Fin.castAdd 2 l))) :=
    contactProfiles_coefficient_definable (preparedCoefficientMixedProfiles R Q r) baseline
      (preparedCoefficientMixedProfiles_state_ne R Q r) _
      (fun k => scalarParameterFunction_definable S (hmixed k) hparameter) hbaseline' hnonneg k
  have hstate : ∀ x ∈ S.region, 0 < (S.coordinate x).2 := by
    intro x hx
    rw [hcoordinates]
    exact hpos x hx
  have hpoint (x : Space (a + 2)) (hx : x ∈ S.region) :=
    hactual baseline x (hgeometry x hx).1 (hgeometry x hx).2.1
      (hgeometry x hx).2.2.1 (hgeometry x hx).2.2.2
  let amplitude := fun p => preparedCoefficientAmplitude R Q r p *
    Real.rpow (baseline p) ((power : ℝ) - 1) * normalization (ordinary p)
  refine exists_annulusRoom_subdivision_reg S ε ordinary X hstate hordinary hcoeff factors
    (fun k => ?_) amplitude 1 r.val (fun _ => one_ne_zero) (fun x hx => ?_) (fun k p => hn k (ordinary p))
    (fun k p Y z => hp k (ordinary p) Y z) (fun k x hx => ?_) (fun x hx => ?_)
  · obtain ⟨B, center, radius, hradius, hroom, hk⟩ := hexplicit k
    refine ⟨B, center, radius, hradius, hroom, ?_⟩
    change parameterPullbackFactor (kernels k) ordinary =
      stateIndependentFactor B ordinary center radius hradius hroom
    rw [hk, parameterPullbackFactor_stateIndependent]
    rfl
  · exact mul_ne_zero (mul_ne_zero
      (preparedCoefficientAmplitude_nonzero R Q r (hgeometry x hx).1 (hN x hx) (hD x hx))
      (ne_of_gt (Real.rpow_pos_of_pos (hgeometry x hx).2.1 _))) (hpoint x hx).1
  · let p : Space a := fun l => x (Fin.castAdd 2 l)
    let τ := (T.coordinate x).1
    let θ := τ - baseline p
    let u := (P.coordinate x).2
    have hsum : baseline p + θ = τ := by dsimp only [θ]; ring
    have hold := preparedCoefficientMonomial_scalar_identity R hV hopen Q E r
      (hgeometry x hx).1 (ne_of_gt (hpos x hx)) (hN x hx) (hD x hx)
    have hfield := preparedCoefficientContact_scalar_identity R Q E r T hbaseline η p
      (hgeometry x hx).2.1 (sub_pos.mpr (hgeometry x hx).2.2.1)
      u (preparedCoefficientAmplitude R Q r p) (power : ℝ) r.val
      (θ := θ) (by rw [hsum, zpow_natCast]; exact hold)
    rw [(hpoint x hx).2.1 k] at hfield
    have hcoord : S.coordinate x = (θ, u) := hcoordinates x
    rw [hcoord, hs]
    simp only [Rat.cast_one, Real.rpow_eq_pow, Real.rpow_one]
    change C.scalar p (θ, u) = _
    change C.scalar p (θ, u) =
      (preparedCoefficientAmplitude R Q r p * Real.rpow (baseline p) ((power : ℝ) - 1)) *
        θ * u ^ (r.val : ℤ) * (normalization (ordinary p) * (factors k).value p (X.value p θ u) 0) at hfield
    exact hfield.trans (by dsimp only [amplitude]; ring)
  · have h := (hpoint x hx).2.2 (hsmall x hx)
    simp only [hcoordinates]
    exact h

#print axioms preparedCoefficient_contact_annulus_subdivision_reg

end Hilbert16.ScalarSubdivision
