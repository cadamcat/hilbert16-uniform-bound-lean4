import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.AnnulusRoomSubdivision
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.Init.AllSmallFarSubdivision
import Hilbert16.RegularSubdivision.Init.ClockSmallFactors
import Hilbert16.RegularSubdivision.Init.Tags
import Hilbert16.RegularSubdivision.WSplit.AllSmallScalarFactors
import Hilbert16.RegularSubdivision.WSplit.ConjugatePoleMultisets
import Hilbert16.RegularSubdivision.WSplit.DirectionalContactSubdivision
import Hilbert16.RegularSubdivision.WSplit.FarLeadingFactors
import Hilbert16.RegularSubdivision.WSplit.FarPreparedScalar
import Hilbert16.RegularSubdivision.WSplit.FarRationalCorrection
import Hilbert16.RegularSubdivision.WSplit.Init.ClockSmallFactors
import Hilbert16.RegularSubdivision.WSplit.Init.Tags
import Hilbert16.RegularSubdivision.WSplit.PhysicalRealPoleFactors
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PolePrefactorData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedAllSmallProfiles
import Hilbert16.RegularSubdivision.WSplit.PreparedAllSmallRegularity
import Hilbert16.RegularSubdivision.WSplit.PreparedEarlierData
import Hilbert16.RegularSubdivision.WSplit.PreparedFarEstimates
import Hilbert16.RegularSubdivision.WSplit.PreparedNumerators
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleDirections
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleExtraction
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleFactors
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedPrefactorData
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.PreparedRatioProfiles
import Hilbert16.RegularSubdivision.WSplit.PreparedRationalCorrection
import Hilbert16.RegularSubdivision.WSplit.PreparedRationalScalar
import Hilbert16.RegularSubdivision.WSplit.RationalPoleFactors
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.RegularSubdivision.WSplit.TranslatedPoleProducts
import Hilbert16.RegularSubdivision.WSplit.ZeroNumerator
import Hilbert16.ScalarSubdivision.AllSmallRationalField
import Hilbert16.ScalarSubdivision.AllSmallScalarFactors
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.FarPreparedScalar
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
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
import Hilbert16.ScalarSubdivision.PreparedAllSmallRegularity
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedPoleExtraction
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RationalPrefactorField
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ShiftedDenominators
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.StateIndependentFactor
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Actual finite annulus subdivisions on all-small prepared far charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (DefAnn)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn parameterBase)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The analytic factors and their profile tolerance are chosen before
the final far cut. Every physical child retaining the prepared coordinates
and satisfying that tolerance has a finite actual annulus subdivision.
Source: 09-subdivision.tex:233–269. -/
theorem PreparedPoleBand_w.allSmall_far_subdivision_init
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
          ∃ D : ScalarPieceSubdivision Q, ∀ k,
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
  refine exists_annulusRoom_subdivision_tag Q ε (E.allSmallOrdinary c.val) X hstate hordinary hcoeff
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

#print axioms PreparedPoleBand_w.allSmall_far_subdivision_init

end Hilbert16.ScalarSubdivision
