import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.ConjugatePoleMultisets
import Hilbert16.RegularSubdivision.WSplit.DirectionalContactSubdivision
import Hilbert16.RegularSubdivision.WSplit.PhysicalRealPoleFactors
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedAllSmallProfiles
import Hilbert16.RegularSubdivision.WSplit.PreparedFarEstimates
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleDirections
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleExtraction
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.PreparedRatioProfiles
import Hilbert16.RegularSubdivision.WSplit.PreparedRationalCorrection
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.AnalyticRoomCuts
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedAllSmallProfiles
import Hilbert16.ScalarSubdivision.PreparedAllSmallRegularity
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Regular actual argument tuples for prepared annulus rooms -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn parameterBase)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand_w.allSmallProfiles_coefficient_definable
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (large : Fin (F.degree j.val) → Bool)
    (k : Fin (E.allSmallProfiles c.val r large).count) :
    GloballySubanalyticOn (preparedClockRegion P (E.preparation.cell c.val))
      (fun x => (E.allSmallProfiles c.val r large).coefficient k (fun l => x (Fin.castAdd 2 l))) := by
  let Q := E.preparation.prepared c.val
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property Q
  have hbase : ∀ x ∈ T.region,
      (fun l => x (Fin.castAdd 2 l)) ∈ parameterBase (E.preparation.cell c.val) := by
    intro x hx
    exact ⟨(P.coordinate x).1, by simpa only [clockBasePoint_eq] using hx.2⟩
  have hQ (k) := scalarParameterFunction_definable T (Q.coefficientDefinable k) hbase
  have hC (k) := scalarParameterFunction_definable T (E.contactCoefficient_definable c.val k) hbase
  have hz : GloballySubanalyticOn T.region (fun _ => (0 : ℝ)) := by
    simpa using globallySubanalytic_polynomialGraphOn T.region_definable
      (0 : MvPolynomial (Fin (a + 2)) ℝ)
  dsimp only [PreparedPoleBand_w.allSmallProfiles, appendScalarProfiles, pureTimeProfiles,
    PreparedPoleBand_w.numeratorProfiles, Hilbert16.ScalarSubdivision.numeratorProfiles,
    PreparedPoleBand_w.poleProfiles, Hilbert16.ScalarSubdivision.poleProfiles] at k ⊢
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · by_cases h : E.contactPower c.val k = 0
    · simp only [Fin.append_left, h, ↓reduceIte]
      exact hz
    · simp only [Fin.append_left, h, ↓reduceIte]
      exact hC k
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [Fin.append_right, Fin.append_left]
      exact globallySubanalyticOn_div (hQ (poleBandCoefficientSlot_w f F j m (nonleadingIndex r k)))
        (hQ (poleBandCoefficientSlot_w f F j m r))
    · cases h : large k
      · simp only [Fin.append_right, h, Bool.false_eq_true, ↓reduceIte]
        exact globallySubanalyticOn_inv (hQ (poleBandRadiusSlot_w f F j m (Sum.inl k)))
      · simp only [Fin.append_right, h, ↓reduceIte]
        exact hQ (poleBandRadiusSlot_w f F j m (Sum.inl k))

def PreparedPoleBand_w.allSmallArguments (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (large : Fin (F.degree j.val) → Bool)
    (x : Space (a + 2)) :
    Space (((E.preparation.prepared c.val).argumentCount + (F.degree j.val + F.degree j.val)) +
      (E.allSmallProfiles c.val r large).count) :=
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)
  let p := fun l => x (Fin.castAdd 2 l)
  Fin.append (E.allSmallOrdinary c.val p)
    ((E.allSmallProfiles c.val r large).value p (T.coordinate x).1 (T.coordinate x).2)

theorem PreparedPoleBand_w.allSmallArguments_definable (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (c : OpenStratifiedClockCell E.preparation)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (large : Fin (F.degree j.val) → Bool)
    (k : Fin (((E.preparation.prepared c.val).argumentCount + (F.degree j.val + F.degree j.val)) +
      (E.allSmallProfiles c.val r large).count)) :
    GloballySubanalyticOn (preparedClockRegion P (E.preparation.cell c.val))
      (fun x => E.allSmallArguments P c r large x k) := by
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)
  have hbase : ∀ x ∈ T.region,
      (fun l => x (Fin.castAdd 2 l)) ∈ parameterBase (E.preparation.cell c.val) := by
    intro x hx
    exact ⟨(P.coordinate x).1, by simpa only [clockBasePoint_eq] using hx.2⟩
  exact scalarProfileArguments_definable T (E.allSmallOrdinary c.val) (E.allSmallProfiles c.val r large)
    (fun k => scalarParameterFunction_definable T (E.allSmallOrdinary_definable c.val k) hbase)
    (E.allSmallProfiles_coefficient_definable P c r large) (fun x hx => hpos x hx.1) k

theorem PreparedPoleBand_w.allSmallArguments_continuous (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (c : OpenStratifiedClockCell E.preparation)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (large : Fin (F.degree j.val) → Bool)
    (p : Space a) :
    ContinuousOn (fun z : Plane => E.allSmallArguments P c r large (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ preparedClockRegion P (E.preparation.cell c.val)} := by
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)
  simp only [PreparedPoleBand_w.allSmallArguments, Fin.append_left]
  exact scalarProfileArguments_continuous T (E.allSmallOrdinary c.val) (E.allSmallProfiles c.val r large)
    (fun x hx => hpos x hx.1) p

/-- Fixed argument rooms give actual open definable physical charts for
the reconstructed prepared tuple. Source: 09-subdivision.tex:233–269. -/
def PreparedPoleBand_w.allSmallRoomPiece (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (c : OpenStratifiedClockCell E.preparation)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (large : Fin (F.degree j.val) → Bool)
    (center : ComplexSpace
      (((E.preparation.prepared c.val).argumentCount + (F.degree j.val + F.degree j.val)) +
        (E.allSmallProfiles c.val r large).count))
    (radius : ℝ) (hradius : 0 < radius) : ScalarIdentityPiece A :=
  argumentRoomPiece
    (preparedClockPiece P (E.preparation.definableCell c.val) c.property (E.preparation.prepared c.val))
    (E.allSmallArguments P c r large) (E.allSmallArguments_definable P hpos c r large)
    (E.allSmallArguments_continuous P hpos c r large) center radius hradius

#print axioms PreparedPoleBand_w.allSmallProfiles_coefficient_definable
#print axioms PreparedPoleBand_w.allSmallArguments_definable
#print axioms PreparedPoleBand_w.allSmallArguments_continuous
#print axioms PreparedPoleBand_w.allSmallRoomPiece

end Hilbert16.ScalarSubdivision
