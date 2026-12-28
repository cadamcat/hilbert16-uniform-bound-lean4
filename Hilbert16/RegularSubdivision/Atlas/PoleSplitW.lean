import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Atlas.AnnulusRoomChart
import Hilbert16.RegularSubdivision.Atlas.Basic
import Hilbert16.RegularSubdivision.Box.AnnulusRoomSubdivision
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.Init.ComparableInitialForms
import Hilbert16.RegularSubdivision.Init.ContactAnnulusSubdivision
import Hilbert16.RegularSubdivision.Init.FarAnnulusSubdivision
import Hilbert16.RegularSubdivision.Init.FarContactSubdivision
import Hilbert16.RegularSubdivision.Init.FarInitialForms
import Hilbert16.RegularSubdivision.Init.PreparedInitialForms
import Hilbert16.RegularSubdivision.Init.Tags
import Hilbert16.RegularSubdivision.WSplit.AllSmallScalarFactors
import Hilbert16.RegularSubdivision.WSplit.ComparableAnalyticActual
import Hilbert16.RegularSubdivision.WSplit.ComparableAnalyticExtensions
import Hilbert16.RegularSubdivision.WSplit.ComparableCoefficientDefinability
import Hilbert16.RegularSubdivision.WSplit.ComparableCoefficientNormalization
import Hilbert16.RegularSubdivision.WSplit.ComparableCompactParameters
import Hilbert16.RegularSubdivision.WSplit.ComparableMeetingData
import Hilbert16.RegularSubdivision.WSplit.ComparableNormalizedRationalData
import Hilbert16.RegularSubdivision.WSplit.ComparablePoleFreeBins
import Hilbert16.RegularSubdivision.WSplit.ComparableRationalIdentity
import Hilbert16.RegularSubdivision.WSplit.ComparableRationalPolynomials
import Hilbert16.RegularSubdivision.WSplit.ComparableStateCharts
import Hilbert16.RegularSubdivision.WSplit.ComparableUniformBoxForms
import Hilbert16.RegularSubdivision.WSplit.ComparableZeroSubdivision
import Hilbert16.RegularSubdivision.WSplit.ConjugatePoleMultisets
import Hilbert16.RegularSubdivision.WSplit.ContactClockScalar
import Hilbert16.RegularSubdivision.WSplit.ContactProfileRegularity
import Hilbert16.RegularSubdivision.WSplit.DirectionalContactSubdivision
import Hilbert16.RegularSubdivision.WSplit.FarLeadingFactors
import Hilbert16.RegularSubdivision.WSplit.FarPreparedScalar
import Hilbert16.RegularSubdivision.WSplit.FarProfileBounds
import Hilbert16.RegularSubdivision.WSplit.FarProfileSubdivision
import Hilbert16.RegularSubdivision.WSplit.FarRationalCorrection
import Hilbert16.RegularSubdivision.WSplit.Init.AllSmallFarSubdivision
import Hilbert16.RegularSubdivision.WSplit.Init.ClockSmallFactors
import Hilbert16.RegularSubdivision.WSplit.Init.FarContactSubdivision
import Hilbert16.RegularSubdivision.WSplit.Init.Tags
import Hilbert16.RegularSubdivision.WSplit.Init.UniformAllSmallFar
import Hilbert16.RegularSubdivision.WSplit.NormalizedComparableDenominator
import Hilbert16.RegularSubdivision.WSplit.PhysicalRealPoleFactors
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PolePrefactorData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedAllSmallProfiles
import Hilbert16.RegularSubdivision.WSplit.PreparedAllSmallRegularity
import Hilbert16.RegularSubdivision.WSplit.PreparedContactBaselines
import Hilbert16.RegularSubdivision.WSplit.PreparedContactFactors
import Hilbert16.RegularSubdivision.WSplit.PreparedContactInput
import Hilbert16.RegularSubdivision.WSplit.PreparedContactScalar
import Hilbert16.RegularSubdivision.WSplit.PreparedEarlierData
import Hilbert16.RegularSubdivision.WSplit.PreparedFarEstimates
import Hilbert16.RegularSubdivision.WSplit.PreparedNumerators
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleDirections
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleExtraction
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleFactors
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedPrefactorData
import Hilbert16.RegularSubdivision.WSplit.PreparedProfileBounds
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.PreparedRatioProfiles
import Hilbert16.RegularSubdivision.WSplit.PreparedRationalCorrection
import Hilbert16.RegularSubdivision.WSplit.PreparedRationalScalar
import Hilbert16.RegularSubdivision.WSplit.RationalPoleFactors
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.ScaledPoleGeometry
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.RegularSubdivision.WSplit.TranslatedPoleProducts
import Hilbert16.RegularSubdivision.WSplit.ZeroNumerator
import Hilbert16.ScalarSubdivision.AllSmallRationalField
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComparableUniformBoxForms
import Hilbert16.ScalarSubdivision.ComparableZeroSubdivision
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.ContactClockScalar
import Hilbert16.ScalarSubdivision.ContactProfileRegularity
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.ContactRationalField
import Hilbert16.ScalarSubdivision.ContactWidth
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.FarPreparedScalar
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.PhysicalNumeratorCuts
import Hilbert16.ScalarSubdivision.PhysicalPoleRational
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PhysicalRationalIdentity
import Hilbert16.ScalarSubdivision.PhysicalScalarData
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedContactFactors
import Hilbert16.ScalarSubdivision.PreparedPoleExtraction
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.ScalarSubdivision.PureTimeContact
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RationalCorrectionFormula
import Hilbert16.ScalarSubdivision.RationalJetFormulaGoal
import Hilbert16.ScalarSubdivision.RationalPrefactorField
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ResonanceMargins
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.ScalarSubdivision.ScalarFactorPullback
import Hilbert16.ScalarSubdivision.ShiftedDenominators
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.SmallTimeArguments
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.ScalarSubdivision.StateIndependentFactor
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
import Hilbert16.ScalarSubdivision.ZeroNumerator
/-! # Literal chart atlases in the pole split of weighted rational fields

Inside one prepared clock cell the initial pole split changes charts only by
restrictions, parameter-only contact clock shifts, parameter-only state
scalings and constant state translations, and its final annulus subdivisions
keep the chart. Hence the atlas of the cell passes to every initial piece.
Source: 09-subdivision.tex:107–340,662–666,746–764.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (DefAnn)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn parameterBase)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The centered state bins of a comparable scaled chart keep literal atlases. -/
theorem PreparedPoleBand_w.comparableBin_atlas (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) (center δ : ℝ)
    (hT : (preparedClockPiece P (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val)).HasLiteralChartAtlas) :
    (centeredStateBinPiece (E.comparableScaledPiece P c hH hpos r) center δ).HasLiteralChartAtlas := by
  apply centeredStateBinPiece_atlas
  unfold PreparedPoleBand_w.comparableScaledPiece
  apply pureStateScalingPiece_atlas
  unfold comparableRadiusPiece
  exact restrictScalarPiece_atlas _ _ _ _ _ hT

/-- The analytic factors and their profile tolerance are chosen before
the final far cut. Every physical child retaining the prepared coordinates
and satisfying that tolerance has a finite actual annulus subdivision.
Source: 09-subdivision.tex:233–269. -/
theorem PreparedPoleBand_w.allSmall_far_subdivision_chart
    (E : PreparedPoleBand_w f F j i (poleBandRetainedData_w F j i earlier))
    (G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val))
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hscalar : ∀ x ∈ P.region,
      P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
        (poleBandNumerator_w f F j i (clockBasePoint P x)).eval (P.coordinate x).2 /
          (translatedPolynomial (fiberPolynomial_w g (clockBasePoint P x))
            ((regularPoleBandCenters_w F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
              (P.coordinate x).2) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation)
      (r : Fin (max f.totalDegree g.totalDegree + 1))
      (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool)
      (V : RealComplexStrongUnits (E.preparation.prepared c.val).unit),
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ (H : ℝ), K < H →
        let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
          (E.preparation.prepared c.val)
        let large := poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b
        ∀ Q : ScalarIdentityPiece A,
          Q.coordinate = T.coordinate → Q.scalar = T.scalar →
          Q.region ⊆ (farRadiusPiece T (E.physicalRadiusFamily P c) H b).region →
          (∀ x ∈ Q.region, poleBandCoefficients_w f F j i r (clockBasePoint P x) ≠ 0) →
          (∀ x ∈ Q.region,
            ‖(E.allSmallProfiles c.val r large).value (fun l => x (Fin.castAdd 2 l))
              (Q.coordinate x).1 (Q.coordinate x).2‖ < δ) →
          ∃ D : ScalarPieceSubdivision Q, ∀ k, (D.piece k).coordinate = Q.coordinate ∧
            Hilbert16.RegularSubdivision.TagAnn (D.piece k) ε (E.cellPieces P) E.linearExponents := by
  obtain ⟨K₀, _, hord⟩ := E.allSmallOrdinary_bound P
  obtain ⟨K, hK, hidentity⟩ := E.far_rational_scalar_identity G P hpos hscalar
  refine ⟨K, hK, fun c r b V => ?_⟩
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)
  let large := poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b
  let X := E.allSmallProfiles c.val r large
  obtain ⟨baseline, δ, hδ, hδε, q, factors, hfactor, hbase, hnormalized, hprofile, hprefactor, hsmall⟩ :=
    E.exists_allSmallScalarFactors_clock c.val r large V G.realIndices G.upperIndices
      (poleBandDenominatorSlot_w f F j m large) (poleBandOldClockSlot_w f F j m) K₀ hε
  refine ⟨δ, hδ, hδε, fun H hH Q hc hs hsub hr hX => ?_⟩
  have hsubT : Q.region ⊆ T.region := fun _ hx => (hsub hx).1
  have hstate : ∀ x ∈ Q.region, 0 < (Q.coordinate x).2 := by
    intro x hx
    rw [hc]
    exact hpos x (hsubT hx).1
  have hparameter : ∀ x ∈ T.region,
      (fun l => x (Fin.castAdd 2 l)) ∈ parameterBase (E.preparation.cell c.val) := by
    intro x hx
    exact ⟨(P.coordinate x).1, by simpa only [clockBasePoint_eq] using hx.2⟩
  have hordinary (k) : GloballySubanalyticOn Q.region
      (fun x => E.allSmallOrdinary c.val (fun l => x (Fin.castAdd 2 l)) k) :=
    globallySubanalyticOn_mono
      (scalarParameterFunction_definable T (E.allSmallOrdinary_definable c.val k) hparameter)
      Q.region_definable hsubT
  have hcoeff (k) : GloballySubanalyticOn Q.region
      (fun x => X.coefficient k (fun l => x (Fin.castAdd 2 l))) :=
    globallySubanalyticOn_mono (E.allSmallProfiles_coefficient_definable P c r large k)
      Q.region_definable hsubT
  have hordinaryBox (x : Space (a + 2)) (hx : x ∈ Q.region) :
      E.allSmallOrdinary c.val (fun l => x (Fin.castAdd 2 l)) ∈
        pureArgumentBox (E.preparation.prepared c.val).argumentCount (F.degree j.val) K₀ :=
    hord c x (hsubT hx)
  refine exists_annulusRoom_subdivision_tag_chart Q ε (E.allSmallOrdinary c.val) X hstate hordinary hcoeff
    factors hfactor (fun p => E.rationalAmplitude c.val r large p * baseline p)
    (E.rationalClockPower c.val r large) ((r.val : ℤ) - poleStatePower large)
    (fun _ _ => ⟨fun k => ⟨c.val, r, large, k, rfl⟩,
      fun x hx l => (hsmall _ (hordinaryBox x hx) _ (hX x hx)).2.2.2 l, T, ⟨c, rfl⟩, hsubT, hc, hs⟩)
    (fun x hx => mul_ne_zero (hidentity c H hH b r V x (hsub hx) (hr x hx)).1
      (hbase _ (hordinaryBox x hx))) hnormalized hprofile ?_
    (fun x hx => let h := hsmall _ (hordinaryBox x hx) _ (hX x hx); ⟨h.1, h.2.1, h.2.2.1⟩)
  intro k x hx
  have h := congrArg Complex.re (hidentity c H hH b r V x (hsub hx) (hr x hx)).2
  rw [← Complex.ofReal_zpow] at h
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, add_zero] at h
  have htime (y : Space (a + 2)) : (Q.coordinate y).1 = (T.coordinate y).1 := congrFun
    (congrArg (fun coordinate y => (coordinate y).1) hc) y
  have hstate' (y : Space (a + 2)) : (Q.coordinate y).2 = (P.coordinate y).2 := by
    rw [hc]
    rfl
  have hp := hprefactor k (fun l => x (Fin.castAdd 2 l))
    (T.coordinate x).1 (P.coordinate x).2 (hordinaryBox x hx)
  rw [hp] at h
  simp only [hs, htime, hstate']
  change _ = (E.rationalAmplitude c.val r large _ * baseline _) * _ * _ * _
  dsimp only [large, X, T] at h ⊢
  exact h.trans (by ring)

/-- All cell, leading-index and pole-extraction alternatives share one
profile tolerance, fixed before the far factor is increased.
Source: 09-subdivision.tex:254–269. -/
theorem PreparedPoleBand_w.uniform_allSmall_far_subdivision_chart
    (E : PreparedPoleBand_w f F j i (poleBandRetainedData_w F j i earlier))
    (G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val))
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hscalar : ∀ x ∈ P.region,
      P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
        (poleBandNumerator_w f F j i (clockBasePoint P x)).eval (P.coordinate x).2 /
          (translatedPolynomial (fiberPolynomial_w g (clockBasePoint P x))
            ((regularPoleBandCenters_w F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
              (P.coordinate x).2)
    (V : ∀ c : OpenStratifiedClockCell E.preparation,
      RealComplexStrongUnits (E.preparation.prepared c.val).unit) {ε : ℝ} (hε : 0 < ε) :
    ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧ δ ≤ ε ∧
      ∀ (c : OpenStratifiedClockCell E.preparation) (H : ℝ), K < H →
        ∀ (r : Fin (max f.totalDegree g.totalDegree + 1))
          (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
            (max f.totalDegree g.totalDegree))) → Bool) (Q : ScalarIdentityPiece A),
          E.IsAllSmallFarChild_init P c r b H δ Q →
            ∃ D : ScalarPieceSubdivision Q, ∀ k, (D.piece k).coordinate = Q.coordinate ∧
              Hilbert16.RegularSubdivision.TagAnn (D.piece k) ε (E.cellPieces P) E.linearExponents := by
  classical
  obtain ⟨K, hK, hall⟩ := E.allSmall_far_subdivision_chart G P hpos hscalar hε
  let I := OpenStratifiedClockCell E.preparation ×
    Fin (max f.totalDegree g.totalDegree + 1) ×
      (Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool)
  letI : Fintype (OpenStratifiedClockCell E.preparation) := Fintype.ofFinite _
  letI : Fintype I := inferInstanceAs (Fintype (_ × _ × _))
  choose δ hδ hδε hworks using
    (fun v : I => hall v.1 v.2.1 v.2.2 (V v.1))
  obtain ⟨η, hη, hηδ⟩ := finite_positive_floor δ hδ
  refine ⟨K, min η ε, hK, lt_min hη hε, min_le_right _ _, fun c H hH r b Q hQ => ?_⟩
  rcases hQ with ⟨hc, hs, hsub, hr, hsmall⟩
  exact hworks (c, r, b) H hH Q hc hs hsub hr
    (fun x hx => (hsmall x hx).trans_le ((min_le_left η ε).trans (hηδ (c, r, b))))

/-- The widths precede every baseline and final far cut. Each actual
contact child with the prescribed old mixed tolerance has a finite
subdivision into normalized annuli with leading time exponent one.
Source: 09-subdivision.tex:130–146,233–269. -/
theorem PreparedPoleBand_w.contact_far_subdivision_chart
    (E : PreparedPoleBand_w f F j i (poleBandRetainedData_w F j i earlier))
    (G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val))
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hscalar : ∀ x ∈ P.region,
      P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
        (poleBandNumerator_w f F j i (clockBasePoint P x)).eval (P.coordinate x).2 /
          (translatedPolynomial (fiberPolynomial_w g (clockBasePoint P x))
            ((regularPoleBandCenters_w F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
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
          (∀ x ∈ Q.region, poleBandCoefficients_w f F j i r (clockBasePoint P x) ≠ 0) →
          (∀ x ∈ Q.region, ∀ l, |(E.mixedProfiles c.val r large).value
            (fun k => x (Fin.castAdd 2 k)) (T.coordinate x).1 (P.coordinate x).2 l| < μ) →
          ∃ D : ScalarPieceSubdivision Q, ∀ k, (D.piece k).coordinate = Q.coordinate ∧
            Hilbert16.RegularSubdivision.TagAnn (D.piece k) ε (E.cellPieces P) E.linearExponents := by
  obtain ⟨K, hK, hidentity⟩ := E.far_rational_scalar_identity G P hpos hscalar
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)
  let large := poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b
  let data := poleBandCorrectionData_w f F j (poleBandPrefactorCount_w F j + (1 + m))
    r large G.realIndices G.upperIndices
  let denominator := poleBandDenominatorSlot_w f F j m large
  let oldClock := poleBandOldClockSlot_w f F j m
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
  refine exists_annulusRoom_subdivision_tag_chart Q ε ordinary X hstate hordinary hcoeff factors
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

/-- Every nonzero prepared far piece has a finite physical subdivision
into actual normalized annuli and actual contact charts. The contact
children retain any prescribed old mixed-profile tolerance.
Source: 09-subdivision.tex:115–146,233–269. -/
theorem PreparedPoleBand_w.far_annulus_or_contact_subdivision_above_chart
    (E : PreparedPoleBand_w f F j i (poleBandRetainedData_w F j i earlier))
    (G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val))
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hscalar : ∀ x ∈ P.region,
      P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
        (poleBandNumerator_w f F j i (clockBasePoint P x)).eval (P.coordinate x).2 /
          (translatedPolynomial (fiberPolynomial_w g (clockBasePoint P x))
            ((regularPoleBandCenters_w F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
              (P.coordinate x).2)
    (V : ∀ c : OpenStratifiedClockCell E.preparation,
      RealComplexStrongUnits (E.preparation.prepared c.val).unit)
    (lower : ℝ)
    {ε η μ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hμ : 0 < μ) :
    ∃ H : ℝ, lower < H ∧ 1 < H ∧ ∀ (c : OpenStratifiedClockCell E.preparation)
      (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool),
      (∃ r, ∀ v ∈ E.preparation.cell c.val, poleBandCoefficients_w f F j i r v ≠ 0) →
      ∃ D : ScalarPieceSubdivision (farRadiusPiece _ (E.physicalRadiusFamily P c) H b),
        ∀ k, ((D.piece k).coordinate = (preparedClockPiece P (E.preparation.definableCell c.val) c.property
          (E.preparation.prepared c.val)).coordinate ∧
          Hilbert16.RegularSubdivision.TagAnn (D.piece k) ε (E.cellPieces P) E.linearExponents) ∨
          E.IsFarContactChild_init P c b η μ (D.piece k) := by
  classical
  obtain ⟨K, δ, hK, hδ, _, hannulus⟩ := E.uniform_allSmall_far_subdivision_chart G P hpos hscalar V hε
  obtain ⟨H, κ, hKH, hH, hκ, hnumerators⟩ :=
    E.far_profile_subdivision_above P hpos (max K lower) (lt_min hδ hμ)
  refine ⟨H, (le_max_right _ _).trans_lt hKH, hH, fun c b hactive => ?_⟩
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)
  obtain ⟨N, hN⟩ := hnumerators c b hactive
  obtain ⟨Dtime, htime⟩ := directionalContactSubdivision_w E P c hδ hη
  let property (Q : ScalarIdentityPiece A) :=
    (Q.coordinate = T.coordinate ∧
      Hilbert16.RegularSubdivision.TagAnn Q ε (E.cellPieces P) E.linearExponents) ∨
      E.IsFarContactChild_init P c b η μ Q
  apply N.exists_refine_property_init property
  intro k
  obtain ⟨r, hNr, hmixed⟩ := hN k
  have hlead (x : Space (a + 2)) (hx : x ∈ (N.piece k).region) :
      poleBandCoefficients_w f F j i r (clockBasePoint P x) ≠ 0 := by
    rw [hNr] at hx
    exact (dominantNumeratorPiece_ratios _ (E.farNumeratorFamily P c H b) κ r x hx).1
  obtain ⟨R, hR⟩ := Dtime.exists_restrict (N.piece k) (fun _ hx => (N.subset k hx).1)
  apply R.exists_refine_property_init property
  intro l
  obtain ⟨v, hv⟩ := hR l
  have hmem (x : Space (a + 2)) (hx : x ∈ (R.piece l).region) :
      x ∈ (N.piece k).region ∧ x ∈ (Dtime.piece v).region := by
    rw [hv] at hx
    exact hx
  rcases htime v with ⟨hc, hs, ht⟩ | ⟨z, s, hz, hs, heq⟩
  · have hcoord : (R.piece l).coordinate = T.coordinate := by rw [hv]; exact hc
    have hscalar' : (R.piece l).scalar = T.scalar := by rw [hv]; exact hs
    have hchild : E.IsAllSmallFarChild_init P c r b H δ (R.piece l) := by
      refine ⟨hcoord, hscalar', fun x hx => N.subset k (hmem x hx).1,
        fun x hx => hlead x (hmem x hx).1, fun x hx => ?_⟩
      rw [hcoord]
      apply E.allSmallProfiles_small c.val r _ _ _ _ hδ
      · intro z hz
        have h := ht x (hmem x hx).2 z hz
        have hp : 0 < Real.rpow (T.coordinate x).1 (E.contactPower c.val z : ℝ) :=
          Real.rpow_pos_of_pos (T.positive_clock x (Dtime.subset v (hmem x hx).2)) _
        simpa only [timeArgumentWeight, abs_mul, abs_of_pos hp] using h
      · intro z
        exact ((hmixed x (hmem x hx).1).2 z).trans_le (min_le_left δ μ)
      · intro z
        exact ((hmixed x (hmem x hx).1).1 z).trans_le (min_le_left δ μ)
    obtain ⟨D, hD⟩ := hannulus c H ((le_max_left _ _).trans_lt hKH) r b (R.piece l) hchild
    exact ⟨D, fun v => Or.inl ⟨(hD v).1.trans hcoord, (hD v).2⟩⟩
  · refine ⟨identityPieceSubdivision (R.piece l), fun _ => Or.inr ?_⟩
    refine ⟨z, s, r, hz, hs, ?_, ?_, ?_, ?_⟩
    · rw [hv, heq]; rfl
    · rw [hv, heq]; rfl
    · intro x hx
      have h := (hmem x hx).2
      rwa [heq] at h
    · intro x hx
      refine ⟨hlead x (hmem x hx).1, ?_⟩
      constructor
      · intro z
        exact ((hmixed x (hmem x hx).1).1 z).trans_le (min_le_right δ μ)
      · intro z
        exact ((hmixed x (hmem x hx).1).2 z).trans_le (min_le_right δ μ)

/-- A single final far factor works for all finite prepared alternatives.
Every active-numerator far piece has an actual finite subdivision into
normalized annuli, including all required contact-clock changes.
Source: 09-subdivision.tex:115–146,233–269. -/
theorem PreparedPoleBand_w.far_annulus_subdivision_atlas
    (E : PreparedPoleBand_w f F j i (poleBandRetainedData_w F j i earlier))
    (G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val))
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hscalar : ∀ x ∈ P.region,
      P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
        (poleBandNumerator_w f F j i (clockBasePoint P x)).eval (P.coordinate x).2 /
          (translatedPolynomial (fiberPolynomial_w g (clockBasePoint P x))
            ((regularPoleBandCenters_w F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
              (P.coordinate x).2)
    (V : ∀ c : OpenStratifiedClockCell E.preparation,
      RealComplexStrongUnits (E.preparation.prepared c.val).unit)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, 1 < H ∧ ∀ (c : OpenStratifiedClockCell E.preparation)
      (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool),
      (∃ r, ∀ v ∈ E.preparation.cell c.val, poleBandCoefficients_w f F j i r v ≠ 0) →
      ∃ D : ScalarPieceSubdivision (farRadiusPiece _ (E.physicalRadiusFamily P c) H b),
        ∀ k, ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
          (E.preparation.prepared c.val)).HasLiteralChartAtlas →
          (D.piece k).HasLiteralChartAtlas) ∧
          Hilbert16.RegularSubdivision.TagAnn (D.piece k) ε (E.cellPieces P) E.linearExponents := by
  classical
  let I := OpenStratifiedClockCell E.preparation ×
    Fin (max f.totalDegree g.totalDegree + 1) ×
      (Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool)
  letI : Fintype (OpenStratifiedClockCell E.preparation) := Fintype.ofFinite _
  letI : Fintype I := inferInstanceAs (Fintype (_ × _ × _))
  choose K η μ hK hη hηhalf hμ hworks using
    (fun v : I => E.contact_far_subdivision_chart G P hpos hscalar v.1 v.2.1 v.2.2 (V v.1) hε)
  obtain ⟨upper, hupper⟩ := (Set.finite_range K).bddAbove
  obtain ⟨η₀, hη₀, hηle⟩ := finite_positive_floor η hη
  obtain ⟨μ₀, hμ₀, hμle⟩ := finite_positive_floor μ hμ
  obtain ⟨H, hHupper, hH, hcover⟩ :=
    E.far_annulus_or_contact_subdivision_above_chart G P hpos hscalar V upper hε hη₀ hμ₀
  refine ⟨H, hH, fun c b hactive => ?_⟩
  obtain ⟨D, hD⟩ := hcover c b hactive
  let T0 := preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)
  apply D.exists_refine_property_init (fun Q => (T0.HasLiteralChartAtlas → Q.HasLiteralChartAtlas) ∧
    Hilbert16.RegularSubdivision.TagAnn Q ε (E.cellPieces P) E.linearExponents)
  intro k
  rcases hD k with hannulus | hcontact
  · refine ⟨identityPieceSubdivision (D.piece k), fun _ => ⟨fun hT => ?_, hannulus.2⟩⟩
    exact ScalarIdentityPiece.HasLiteralChartAtlas.mono (P := T0)
      (fun x hx => (D.subset k hx).1) (fun x _ => congrFun hannulus.1 x) hT
  · obtain ⟨l, s, r, _, hs, hc, hscalar', hsub, hinherit⟩ := hcontact
    let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val)
    let baseline := fun p => s * contactScale (E.contactCoefficient c.val l p)
      (E.contactPower c.val l : ℝ)
    have hb := contactBaseline_definable (E.contactCoefficient_definable c.val l)
      (E.contactPower c.val l) s
    let v : I := (c, r, b)
    have hKH : K v < H := (hupper (Set.mem_range_self v)).trans_lt hHupper
    suffices hW : ∃ D' : ScalarPieceSubdivision (D.piece k), ∀ k',
        (D'.piece k').coordinate = (D.piece k).coordinate ∧
          Hilbert16.RegularSubdivision.TagAnn (D'.piece k') ε (E.cellPieces P) E.linearExponents by
      obtain ⟨D', hD'⟩ := hW
      refine ⟨D', fun k' => ⟨fun hT => ?_, (hD' k').2⟩⟩
      have hC := pureTimeContactPiece_atlas T (E.contactCoefficient_definable c.val l)
        (E.contactPower c.val l) s η₀ hT
      have hDk := ScalarIdentityPiece.HasLiteralChartAtlas.mono hsub (fun x _ => congrFun hc x) hC
      exact ScalarIdentityPiece.HasLiteralChartAtlas.mono (D'.subset k')
        (fun x _ => congrFun (hD' k').1 x) hDk
    apply hworks v H hKH baseline hb (D.piece k)
    · exact hc.trans (contactClockPiece_coordinate_width T hb η₀ (η v))
    · exact hscalar'.trans (contactClockPiece_scalar_width T hb η₀ (η v))
    · exact fun x hx => contactClockPiece_region_mono T hb hη₀ (hηle v) (hsub hx)
    · exact D.subset k
    · exact fun x hx => (hinherit x hx).1
    · intro x hx z
      dsimp only [PreparedPoleBand_w.mixedProfiles, appendScalarProfiles] at z ⊢
      refine Fin.addCases (fun z => ?_) (fun z => ?_) z
      · simp only [ScalarProfiles.value, Fin.append_left]
        have h := ((hinherit x hx).2.2 z).trans_le (hμle v)
        exact h
      · simp only [ScalarProfiles.value, Fin.append_right]
        have h := ((hinherit x hx).2.1 z).trans_le (hμle v)
        exact h

/-- The final far split retains zero scalar charts directly and uses
normalized annuli on every active numerator cell.
Source: 09-subdivision.tex:164–178,233–269. -/
theorem PreparedPoleBand_w.far_zero_or_annulus_subdivision_atlas
    (E : PreparedPoleBand_w f F j i (poleBandRetainedData_w F j i earlier))
    (G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val))
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hscalar : ∀ x ∈ P.region,
      P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
        (poleBandNumerator_w f F j i (clockBasePoint P x)).eval (P.coordinate x).2 /
          (translatedPolynomial (fiberPolynomial_w g (clockBasePoint P x))
            ((regularPoleBandCenters_w F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
              (P.coordinate x).2)
    (V : ∀ c : OpenStratifiedClockCell E.preparation,
      RealComplexStrongUnits (E.preparation.prepared c.val).unit)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, 1 < H ∧ ∀ (c : OpenStratifiedClockCell E.preparation)
      (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool),
      ∃ D : ScalarPieceSubdivision (farRadiusPiece _ (E.physicalRadiusFamily P c) H b),
        ∀ k, ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
          (E.preparation.prepared c.val)).HasLiteralChartAtlas →
          (D.piece k).HasLiteralChartAtlas) ∧ ((∀ x ∈ (D.piece k).region, (D.piece k).scalar
          (fun l => x (Fin.castAdd 2 l)) ((D.piece k).coordinate x) = 0) ∨
          Hilbert16.RegularSubdivision.TagAnn (D.piece k) ε (E.cellPieces P) E.linearExponents) := by
  obtain ⟨H, hH, hD⟩ := E.far_annulus_subdivision_atlas G P hpos hscalar V hε
  refine ⟨H, hH, fun c b => ?_⟩
  rcases E.numerator_zero_or_active c with hz | hactive
  · refine ⟨identityPieceSubdivision _, fun _ => ⟨fun hT => ?_, Or.inl ?_⟩⟩
    · exact ScalarIdentityPiece.HasLiteralChartAtlas.mono (fun x hx => hx.1) (fun _ _ => rfl) hT
    intro x hx
    exact E.scalar_zero_of_numerator_zero P hscalar c hz x hx.1
  · obtain ⟨D, hD⟩ := hD c b hactive
    exact ⟨D, fun k => ⟨(hD k).1, Or.inr (hD k).2⟩⟩

theorem PreparedPoleBand_w.comparable_bin_initialForms_atlas
    (hformula : RationalJetFormulaStatement) (hupper : NormalizedRationalUpperBoundStatement)
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hsep : ∀ x ∈ P.region, ∀ k, (P.coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - poleBandDisplacement_w F j i k (clockBasePoint P x)‖)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (hrat : ∀ x ∈ (E.comparableScaledPiece P c hH hpos r).region,
      let S := E.comparableScaledPiece P c hH hpos r
      S.scalar (fun l => x (Fin.castAdd 2 l)) (S.coordinate x) =
        (E.comparableNumerator c.val r (clockBasePoint S x)).eval (S.coordinate x).2 /
          (E.comparableDenominator c.val r (clockBasePoint S x)).eval (S.coordinate x).2)
    (center δ : ℝ) (hδpos : 0 < δ) (hδ : δ < (2 * H)⁻¹ / 8) :
    ∃ D : ScalarPieceSubdivision (centeredStateBinPiece (E.comparableScaledPiece P c hH hpos r) center δ),
      ∀ k, ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
          (E.preparation.prepared c.val)).HasLiteralChartAtlas →
        (D.piece k).HasLiteralChartAtlas) ∧ ((∀ x ∈ (D.piece k).region,
        (D.piece k).scalar (fun l => x (Fin.castAdd 2 l)) ((D.piece k).coordinate x) = 0) ∨
        ∃ B : UniformBoxForm (D.piece k), B.Certified) := by
  obtain ⟨D, hD⟩ := E.comparable_zero_or_nonzero_subdivision P c hH hpos r center δ hrat
  refine ⟨D, fun k => ?_⟩
  obtain ⟨hcoord, hscalar, hz | hN⟩ := hD k
  · exact ⟨fun hT => (E.comparableBin_atlas P c hH hpos r center δ hT).mono (D.subset k)
      (fun x _ => congrFun hcoord x), Or.inl hz⟩
  · refine ⟨fun hT => (E.comparableBin_atlas P c hH hpos r center δ hT).mono (D.subset k)
      (fun x _ => congrFun hcoord x), Or.inr ?_⟩
    exact (E.comparable_uniformBoxForm hformula hupper P c hH hpos hsep r hrat
      center δ hδpos hδ (D.piece k) (D.subset k) hcoord hscalar hN)

/-- Every comparable radius cut has a finite physical subdivision into
zero fields or actual uniform rational-jet boxes. The finite centered
bins and the coefficient degeneracies are all retained.
Source: 09-subdivision.tex:271–289,313–340. -/
theorem PreparedPoleBand_w.comparable_initialForms_atlas
    (hformula : RationalJetFormulaStatement) (hupper : NormalizedRationalUpperBoundStatement)
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hsep : ∀ x ∈ P.region, ∀ k, (P.coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - poleBandDisplacement_w F j i k (clockBasePoint P x)‖)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (hrat : ∀ x ∈ (E.comparableScaledPiece P c hH hpos r).region,
      let S := E.comparableScaledPiece P c hH hpos r
      S.scalar (fun l => x (Fin.castAdd 2 l)) (S.coordinate x) =
        (E.comparableNumerator c.val r (clockBasePoint S x)).eval (S.coordinate x).2 /
          (E.comparableDenominator c.val r (clockBasePoint S x)).eval (S.coordinate x).2) :
    ∃ D : ScalarPieceSubdivision (comparableRadiusPiece _ (E.physicalRadiusFamily P c) H
      (radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree) r)),
      ∀ k, ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
          (E.preparation.prepared c.val)).HasLiteralChartAtlas →
        (D.piece k).HasLiteralChartAtlas) ∧ ((∀ x ∈ (D.piece k).region,
        (D.piece k).scalar (fun l => x (Fin.castAdd 2 l)) ((D.piece k).coordinate x) = 0) ∨
        ∃ B : UniformBoxForm (D.piece k), B.Certified) := by
  obtain ⟨δ, hδpos, hδ, D, hD⟩ := E.comparable_poleFree_bins P c hH hpos hsep r
  apply D.exists_refine_property_init (fun Q => ((preparedClockPiece P
    (E.preparation.definableCell c.val) c.property (E.preparation.prepared c.val)).HasLiteralChartAtlas →
      Q.HasLiteralChartAtlas) ∧ ((∀ x ∈ Q.region,
    Q.scalar (fun l => x (Fin.castAdd 2 l)) (Q.coordinate x) = 0) ∨ ∃ B : UniformBoxForm Q, B.Certified))
  intro k
  obtain ⟨center, hcenter, _⟩ := hD k
  rw [hcenter]
  exact E.comparable_bin_initialForms_atlas hformula hupper P c hH hpos hsep r hrat center δ hδpos hδ

/-- One finite physical refinement of each prepared clock chart supplies
zero fields, uniform comparable boxes or normalized far annuli.
Source: 09-subdivision.tex:148–340. -/
theorem PreparedPoleBand_w.prepared_initialForms_init_atlas
    (hformula : RationalJetFormulaStatement) (hupper : NormalizedRationalUpperBoundStatement)
    (E : PreparedPoleBand_w f F j i (poleBandRetainedData_w F j i earlier))
    (G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val))
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hscalar : ∀ x ∈ P.region,
      P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
        (poleBandNumerator_w f F j i (clockBasePoint P x)).eval (P.coordinate x).2 /
          (translatedPolynomial (fiberPolynomial_w g (clockBasePoint P x))
            ((regularPoleBandCenters_w F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
              (P.coordinate x).2)
    (hden : ∀ x ∈ P.region,
      (translatedPolynomial (fiberPolynomial_w g (clockBasePoint P x))
        ((regularPoleBandCenters_w F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
          (P.coordinate x).2 ≠ 0)
    (hsep : ∀ x ∈ P.region, ∀ k, (P.coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - poleBandDisplacement_w F j i k (clockBasePoint P x)‖)
    {ε : ℝ} (hε : 0 < ε) (c : OpenStratifiedClockCell E.preparation)
    (hcell : (preparedClockPiece P (E.preparation.definableCell c.val)
      c.property (E.preparation.prepared c.val)).HasLiteralChartAtlas) :
    ∃ D : ScalarPieceSubdivision (preparedClockPiece P (E.preparation.definableCell c.val)
      c.property (E.preparation.prepared c.val)),
      ∀ k, (D.piece k).HasLiteralChartAtlas ∧
        ((∀ x ∈ (D.piece k).region,
          (D.piece k).scalar (fun l => x (Fin.castAdd 2 l)) ((D.piece k).coordinate x) = 0) ∨
        (∃ B : UniformBoxForm (D.piece k), B.Certified) ∨
        Hilbert16.RegularSubdivision.TagAnn (D.piece k) ε (E.cellPieces P) E.linearExponents) := by
  classical
  let V (t : OpenStratifiedClockCell E.preparation) :
      RealComplexStrongUnits (E.preparation.prepared t.val).unit :=
    Classical.choice (PreparedFamily.realComplexStrongUnits (E.preparation.prepared t.val))
  obtain ⟨H, hH, hfar⟩ := E.far_zero_or_annulus_subdivision_atlas G P hpos hscalar V hε
  have hHpos : 0 < H := zero_lt_one.trans hH
  apply (E.radiusSubdivision P c hHpos hpos).exists_refine_property_init (fun Q =>
    Q.HasLiteralChartAtlas ∧ ((∀ x ∈ Q.region, Q.scalar (fun l => x (Fin.castAdd 2 l)) (Q.coordinate x) = 0) ∨
      (∃ B : UniformBoxForm Q, B.Certified) ∨ Hilbert16.RegularSubdivision.TagAnn Q ε (E.cellPieces P) E.linearExponents))
  intro k
  rcases E.radiusSubdivision_cases P c hHpos hpos k with ⟨b, hb⟩ | ⟨s, hs⟩
  · rw [hb]
    obtain ⟨D, hD⟩ := hfar c b
    exact ⟨D, fun k => ⟨(hD k).1 hcell, (hD k).2.imp id Or.inr⟩⟩
  · rw [hs]
    let r := (radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree)).symm s
    have heq : radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree) r = s :=
      Equiv.apply_symm_apply _ _
    rw [← heq]
    have hrat := E.comparableScaledPiece_scalar_rational P hscalar hden c hHpos hpos r
    obtain ⟨D, hD⟩ := E.comparable_initialForms_atlas hformula hupper P c hHpos hpos hsep r hrat
    exact ⟨D, fun k => ⟨(hD k).1 hcell, (hD k).2.imp id Or.inl⟩⟩

end Hilbert16.ScalarSubdivision
