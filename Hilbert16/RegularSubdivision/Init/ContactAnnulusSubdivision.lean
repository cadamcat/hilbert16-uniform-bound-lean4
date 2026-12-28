import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.AnnulusRoomSubdivision
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.Init.Tags
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.ContactClockScalar
import Hilbert16.ScalarSubdivision.ContactProfileRegularity
import Hilbert16.ScalarSubdivision.ContactRationalField
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DirectionalContactSubdivision
import Hilbert16.ScalarSubdivision.FarPreparedScalar
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PolePrefactorData
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedContactFactors
import Hilbert16.ScalarSubdivision.PreparedContactInput
import Hilbert16.ScalarSubdivision.PreparedPoleExtraction
import Hilbert16.ScalarSubdivision.PreparedPrefactorData
import Hilbert16.ScalarSubdivision.PreparedRadiusCuts
import Hilbert16.ScalarSubdivision.PreparedRationalCorrection
import Hilbert16.ScalarSubdivision.PreparedRationalScalar
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RationalCorrectionFormula
import Hilbert16.ScalarSubdivision.RationalPrefactorField
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ScalarFactorPullback
import Hilbert16.ScalarSubdivision.StateIndependentFactor
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Actual normalized annuli on prepared rational contact charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (DefAnn)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn parameterBase)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The widths precede every baseline and final far cut. Each actual
contact child with the prescribed old mixed tolerance has a finite
subdivision into normalized annuli with leading time exponent one.
Source: 09-subdivision.tex:130–146,233–269. -/
theorem PreparedPoleBand.contact_far_subdivision_init
    (E : PreparedPoleBand f F j i (poleBandRetainedData F j i earlier))
    (G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val))
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hscalar : ∀ x ∈ P.region,
      P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
        (poleBandNumerator f F j i (clockBasePoint P x)).eval (P.coordinate x).2 /
          (translatedPolynomial (fiberPolynomial g (clockBasePoint P x))
            ((regularPoleBandCenters F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
              (P.coordinate x).2)
    (c : OpenStratifiedClockCell E.preparation)
    (r : Fin (max f.totalDegree g.totalDegree + 1))
    (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
      (max f.totalDegree g.totalDegree))) → Bool)
    (V : RealComplexStrongUnits (E.preparation.prepared c.val).unit)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K η μ : ℝ, 1 ≤ K ∧ 0 < η ∧ η ≤ 1 / 2 ∧ 0 < μ ∧
      ∀ (H : ℝ), K < H → ∀ (baseline : Space a → ℝ)
        (hbaseline : GloballySubanalyticOn (parameterBase (E.preparation.cell c.val)) baseline),
        let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
          (E.preparation.prepared c.val)
        let C := contactClockPiece T hbaseline η
        let large := poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b
        ∀ Q : ScalarIdentityPiece A,
          Q.coordinate = C.coordinate → Q.scalar = C.scalar → Q.region ⊆ C.region →
          Q.region ⊆ (farRadiusPiece T (E.physicalRadiusFamily P c) H b).region →
          (∀ x ∈ Q.region, poleBandCoefficients f F j i r (clockBasePoint P x) ≠ 0) →
          (∀ x ∈ Q.region, ∀ l, |(E.mixedProfiles c.val r large).value
            (fun k => x (Fin.castAdd 2 k)) (T.coordinate x).1 (P.coordinate x).2 l| < μ) →
          ∃ D : ScalarPieceSubdivision Q, ∀ k,
            Hilbert16.RegularSubdivision.TagAnn (D.piece k) ε (E.cellPieces P) E.linearExponents := by
  obtain ⟨K, hK, hidentity⟩ := E.far_rational_scalar_identity G P hpos hscalar
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)
  let large := poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b
  let data := poleBandCorrectionData f F j (poleBandPrefactorCount F j + (1 + m))
    r large G.realIndices G.upperIndices
  let denominator := poleBandDenominatorSlot f F j m large
  let oldClock := poleBandOldClockSlot f F j m
  let power := E.rationalClockPower c.val r large
  obtain ⟨η, μ, hη, hηhalf, hμ, normalization, count, kernels, hexplicit, hn, hp, hactual⟩ :=
    E.exists_contactFactors P c r large V data denominator oldClock (power : ℝ) hε
  refine ⟨K, η, μ, hK, hη, hηhalf, hμ, fun H hH baseline hbaseline Q hc hs hcontact hfar hr hsmall => ?_⟩
  let C := contactClockPiece T hbaseline η
  let ordinary := E.contactBaselineData c.val baseline
  let X := E.contactProfiles c.val r large baseline
  let factors : Fin count → ScalarFactor a X.count :=
    fun k => parameterPullbackFactor (kernels k) ordinary
  have hcoordinates (x : Space (a + 2)) : Q.coordinate x =
      ((T.coordinate x).1 - baseline (fun k => x (Fin.castAdd 2 k)), (P.coordinate x).2) := by
    rw [hc]
    change (1 * ((T.coordinate x).1 - baseline (fun k => x (Fin.castAdd 2 k))),
      (T.coordinate x).2) = _
    simp only [one_mul]
    rfl
  have hgeometry (x : Space (a + 2)) (hx : x ∈ Q.region) :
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
  have hparameter : ∀ x ∈ Q.region,
      (fun k => x (Fin.castAdd 2 k)) ∈ parameterBase (E.preparation.cell c.val) := by
    intro x hx
    have h := hcontact hx
    exact h.2.1
  have hbaseline' := scalarParameterFunction_definable Q hbaseline hparameter
  have hnonneg := fun x hx => (hgeometry x hx).2.1.le
  have hordinary (k) : GloballySubanalyticOn Q.region
      (fun x => ordinary (fun l => x (Fin.castAdd 2 l)) k) :=
    E.contactBaselineData_definable c.val baseline _
      (fun k => scalarParameterFunction_definable Q (E.contactCoefficient_definable c.val k) hparameter)
      hbaseline' hnonneg k
  have hcoeff (k) : GloballySubanalyticOn Q.region
      (fun x => X.coefficient k (fun l => x (Fin.castAdd 2 l))) :=
    contactProfiles_coefficient_definable (E.mixedProfiles c.val r large) baseline
      (E.mixedProfiles_state_ne c.val r large) _
      (fun k => scalarParameterFunction_definable Q
        (E.mixedProfiles_coefficient_definable c.val r large k) hparameter)
      hbaseline' hnonneg k
  have hstate : ∀ x ∈ Q.region, 0 < (Q.coordinate x).2 := by
    intro x hx
    rw [hc]
    exact hpos x (hgeometry x hx).1.1
  have hpoint (x : Space (a + 2)) (hx : x ∈ Q.region) :=
    hactual baseline x (hgeometry x hx).1 (hgeometry x hx).2.1
      (hgeometry x hx).2.2.1 (hgeometry x hx).2.2.2
  let amplitude := fun p => E.rationalAmplitude c.val r large p *
    Real.rpow (baseline p) ((power : ℝ) - 1) * normalization (ordinary p)
  refine exists_annulusRoom_subdivision_tag Q ε ordinary X hstate hordinary hcoeff factors
    (fun k => ?_) amplitude 1 ((r.val : ℤ) - poleStatePower large)
    (fun _ h1 => absurd h1 one_ne_zero)
    (fun x hx => ?_) (fun k p => hn k (ordinary p))
    (fun k p Y z => hp k (ordinary p) Y z) (fun k x hx => ?_) (fun x hx => ?_)
  · obtain ⟨B, center, radius, hradius, hroom, hk⟩ := hexplicit k
    refine ⟨B, center, radius, hradius, hroom, ?_⟩
    change parameterPullbackFactor (kernels k) ordinary =
      stateIndependentFactor B ordinary center radius hradius hroom
    rw [hk, parameterPullbackFactor_stateIndependent]
    rfl
  · exact mul_ne_zero (mul_ne_zero (hidentity c H hH b r V x (hfar hx) (hr x hx)).1
      (ne_of_gt (Real.rpow_pos_of_pos (hgeometry x hx).2.1 _))) (hpoint x hx).1
  · let p : Space a := fun l => x (Fin.castAdd 2 l)
    let τ := (T.coordinate x).1
    let θ := τ - baseline p
    let u := (P.coordinate x).2
    have hsum : baseline p + θ = τ := by dsimp only [θ]; ring
    have hold := (hidentity c H hH b r V x (hfar hx) (hr x hx)).2
    have hfield := E.contactClock_scalar_identity c.val r large V data denominator oldClock T
      hbaseline η p (hgeometry x hx).2.1 (sub_pos.mpr (hgeometry x hx).2.2.1)
      u (E.rationalAmplitude c.val r large p) (power : ℝ) ((r.val : ℤ) - poleStatePower large)
      (θ := θ) (by rw [hsum]; exact hold)
    have hreal := congrArg Complex.re hfield
    rw [← Complex.ofReal_zpow] at hreal
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, add_zero] at hreal
    rw [(hpoint x hx).2.1 k] at hreal
    have hcoord : Q.coordinate x = (θ, u) := hcoordinates x
    rw [hcoord, hs]
    simp only [Rat.cast_one, Real.rpow_eq_pow, Real.rpow_one]
    change C.scalar p (θ, u) = _
    change C.scalar p (θ, u) =
      (E.rationalAmplitude c.val r large p * Real.rpow (baseline p) ((power : ℝ) - 1)) *
        θ * u ^ ((r.val : ℤ) - poleStatePower large) *
          (normalization (ordinary p) * (factors k).value p (X.value p θ u) 0) at hreal
    exact hreal.trans (by dsimp only [amplitude]; ring)
  · have h := (hpoint x hx).2.2 (hsmall x hx)
    simp only [hcoordinates]
    exact h

#print axioms PreparedPoleBand.contact_far_subdivision_init

end Hilbert16.ScalarSubdivision
