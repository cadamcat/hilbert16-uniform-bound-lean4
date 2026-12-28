import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.Init.AllSmallFarSubdivision
import Hilbert16.RegularSubdivision.Init.Tags
import Hilbert16.RegularSubdivision.Init.UniformAllSmallFar
import Hilbert16.RegularSubdivision.WSplit.AllSmallScalarFactors
import Hilbert16.RegularSubdivision.WSplit.ConjugatePoleMultisets
import Hilbert16.RegularSubdivision.WSplit.DirectionalContactSubdivision
import Hilbert16.RegularSubdivision.WSplit.FarLeadingFactors
import Hilbert16.RegularSubdivision.WSplit.FarPreparedScalar
import Hilbert16.RegularSubdivision.WSplit.FarRationalCorrection
import Hilbert16.RegularSubdivision.WSplit.Init.AllSmallFarSubdivision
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
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PhysicalPoleRational
import Hilbert16.ScalarSubdivision.PhysicalRationalIdentity
import Hilbert16.ScalarSubdivision.PhysicalScalarData
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedPoleExtraction
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ResonanceMargins
import Hilbert16.ScalarSubdivision.ShiftedDenominators
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # One profile tolerance for every prepared far alternative -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (DefAnn)

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def PreparedPoleBand_w.IsAllSmallFarChild_init
    (E : PreparedPoleBand_w f F j i (poleBandRetainedData_w F j i earlier))
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (r : Fin (max f.totalDegree g.totalDegree + 1))
    (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
      (max f.totalDegree g.totalDegree))) → Bool) (H δ : ℝ) (Q : ScalarIdentityPiece A) : Prop :=
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)
  let large := poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b
  Q.coordinate = T.coordinate ∧ Q.scalar = T.scalar ∧
    Q.region ⊆ (farRadiusPiece T (E.physicalRadiusFamily P c) H b).region ∧
    (∀ x ∈ Q.region, poleBandCoefficients_w f F j i r (clockBasePoint P x) ≠ 0) ∧
    ∀ x ∈ Q.region,
      ‖(E.allSmallProfiles c.val r large).value (fun l => x (Fin.castAdd 2 l))
        (Q.coordinate x).1 (Q.coordinate x).2‖ < δ

/-- All cell, leading-index and pole-extraction alternatives share one
profile tolerance, fixed before the far factor is increased.
Source: 09-subdivision.tex:254–269. -/
theorem PreparedPoleBand_w.uniform_allSmall_far_subdivision_init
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
            ∃ D : ScalarPieceSubdivision Q, ∀ k, Hilbert16.RegularSubdivision.TagAnn (D.piece k) ε (E.cellPieces P) E.linearExponents := by
  classical
  obtain ⟨K, hK, hall⟩ := E.allSmall_far_subdivision_init G P hpos hscalar hε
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

#print axioms PreparedPoleBand_w.uniform_allSmall_far_subdivision_init

end Hilbert16.ScalarSubdivision
