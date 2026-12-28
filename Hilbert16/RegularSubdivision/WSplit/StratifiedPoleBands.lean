import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientStrata
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Actual prepared physical charts on every numerator stratum -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {a m : ℕ} {g : PolyFamily_w (a + 1)}

abbrev poleBandDataCount_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F) (m : ℕ) : ℕ :=
  Fintype.card (RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) +
    (max f.totalDegree g.totalDegree + 1 + (F.degree j.val + (F.degree j.val + (3 + m))))

def poleBandJointData_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ) :
    Fin (poleBandDataCount_w f F j m) → Space (a + 1) → ℝ :=
  jointRadiusData (poleBandDisplacement_w F j i) (poleBandCoefficients_w f F j i)
    (poleBandExtraData_w f F j i earlier)

theorem poleBandJointData_definable_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ k, GloballySubanalyticOn (F.base j.val) (earlier k))
    (k : Fin (poleBandDataCount_w f F j m)) :
    GloballySubanalyticOn (F.base j.val) (poleBandJointData_w f F j i earlier k) :=
  jointRadiusData_definable _ _ _ (poleBandDisplacement_re_definable_w F j i)
    (poleBandDisplacement_im_definable_w F j i) (poleBandCoefficients_definable_w f F j i)
      (poleBandExtraData_definable_w f F j i earlier hearlier) k

/-- A signed pole band carries all numerator zero patterns, the complete
radius list, pole directions, centers, derivatives and earlier time data.
Source: 09-subdivision.tex:174–204. -/
structure PreparedPoleBand_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ) where
  strata : RegularCoefficientStrata (F.base j.val) (poleBandCoefficients_w f F j i)
  preparation : StratifiedPreparation strata (poleBandJointData_w f F j i earlier)

theorem preparedPoleBand_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ k, GloballySubanalyticOn (F.base j.val) (earlier k)) :
    Nonempty (PreparedPoleBand_w f F j i earlier) := by
  obtain ⟨S⟩ := regularPoleBandCoefficientStrata_w f F j i
  obtain ⟨E⟩ := stratifiedPreparation S (poleBandJointData_w f F j i earlier)
    (poleBandJointData_definable_w f F j i earlier hearlier)
  exact ⟨⟨S, E⟩⟩

variable {d : ℕ} {A : PolynomialFieldFamily d a}

theorem poleBandPiece_base_w (P : ScalarIdentityPiece A)
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (x : Space (a + 2))
    (hx : x ∈ (nearestCenterPiece P (regularPoleBandCenters_w F j) i).region) :
    clockBasePoint (nearestCenterPiece P (regularPoleBandCenters_w F j) i) x ∈ F.base j.val := by
  rw [nearestCenterPiece_clockBasePoint]
  exact (physicalFiberInterior_subset _ hx).1.2

def PreparedPoleBand_w.subdivision (P : ScalarIdentityPiece A)
    {f : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ} (E : PreparedPoleBand_w f F j i earlier) :
    ScalarPieceSubdivision (nearestCenterPiece P (regularPoleBandCenters_w F j) i) :=
  stratifiedClockSubdivision (nearestCenterPiece P (regularPoleBandCenters_w F j) i)
    E.preparation (poleBandPiece_base_w P F j i)

theorem PreparedPoleBand_w.subdivision_piece (P : ScalarIdentityPiece A)
    {f : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ} (E : PreparedPoleBand_w f F j i earlier)
    (k : Fin (E.subdivision P).count) :
    ∃ c : OpenStratifiedClockCell E.preparation,
      (E.subdivision P).piece k = preparedClockPiece
        (nearestCenterPiece P (regularPoleBandCenters_w F j) i)
        (E.preparation.definableCell c.val) c.property (E.preparation.prepared c.val) :=
  stratifiedClockSubdivision_piece _ E.preparation (poleBandPiece_base_w P F j i) k

theorem PreparedPoleBand_w.subdivision_positive_state (P : ScalarIdentityPiece A)
    {f : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ} (E : PreparedPoleBand_w f F j i earlier)
    (k : Fin (E.subdivision P).count) (x : Space (a + 2))
    (hx : x ∈ ((E.subdivision P).piece k).region) :
    0 < (((E.subdivision P).piece k).coordinate x).2 := by
  apply stratifiedClockSubdivision_positive_state _ E.preparation (poleBandPiece_base_w P F j i) ?_ k x hx
  intro y hy
  exact movingCenterPiece_positive_state P ((regularPoleBandCenters_w F j).single i.1).value
    (stateSign_sign i.2) (nearestCenterDomain P (regularPoleBandCenters_w F j) i) y hy

#print axioms poleBandJointData_definable_w
#print axioms preparedPoleBand_w
#print axioms PreparedPoleBand_w.subdivision_piece
#print axioms PreparedPoleBand_w.subdivision_positive_state

end Hilbert16.ScalarSubdivision
