import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.PreparedRadiusCuts
import Hilbert16.ScalarSubdivision.PreparedRadiusRegularity
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Actual far and comparable cuts for all prepared pole radii -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def PreparedPoleBand_w.physicalRadiusFamily (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation) :
    PhysicalRadiusFamily (preparedClockPiece P (E.preparation.definableCell c.val)
      c.property (E.preparation.prepared c.val))
      (Fintype.card (RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))) where
  value r x := E.radiusScale c.val
    ((radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree)).symm r)
    (fun k => x (Fin.castAdd 2 k))
    ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val)).coordinate x).1
  definable r := E.radiusScale_definable P c _
  continuous r p := by
    simpa only [Fin.append_left, preparedClockPiece, clockChangePiece, preparedClockDomain] using E.radiusScale_continuous P c
      ((radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree)).symm r) p
  nonnegative r x hx := E.radiusScale_nonnegative P c _ x hx

def PreparedPoleBand_w.radiusSubdivision (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    {H : ℝ} (hH : 0 < H) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2) :
    ScalarPieceSubdivision (preparedClockPiece P (E.preparation.definableCell c.val)
      c.property (E.preparation.prepared c.val)) :=
  radiusCutSubdivision _ (E.physicalRadiusFamily P c) hH (fun x hx => hpos x hx.1)

theorem PreparedPoleBand_w.radiusSubdivision_cases (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    {H : ℝ} (hH : 0 < H) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (k : Fin (E.radiusSubdivision P c hH hpos).count) :
    (∃ b, (E.radiusSubdivision P c hH hpos).piece k =
      farRadiusPiece _ (E.physicalRadiusFamily P c) H b) ∨
    ∃ r, (E.radiusSubdivision P c hH hpos).piece k =
      comparableRadiusPiece _ (E.physicalRadiusFamily P c) H r :=
  radiusCutSubdivision_cases _ (E.physicalRadiusFamily P c) hH (fun x hx => hpos x hx.1) k

/-- The far label controls every complete-list radius, including pole
moduli even when there are no numerator balance radii. -/
theorem PreparedPoleBand_w.far_piece_alternatives (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (H : ℝ) (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
      (max f.totalDegree g.totalDegree))) → Bool) (x : Space (a + 2))
    (hx : x ∈ (farRadiusPiece _ (E.physicalRadiusFamily P c) H b).region)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) :
    let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val)
    let s := E.radiusScale c.val r (fun k => x (Fin.castAdd 2 k)) (T.coordinate x).1
    H * s < (T.coordinate x).2 ∨ H * (T.coordinate x).2 < s := by
  have h := hx.2 (radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree) r)
  have heq : (E.physicalRadiusFamily P c).value
      (radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree) r) x =
      E.radiusScale c.val r (fun k => x (Fin.castAdd 2 k))
        ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
          (E.preparation.prepared c.val)).coordinate x).1 := by
    simp only [PreparedPoleBand_w.physicalRadiusFamily, Equiv.symm_apply_apply]
  rw [heq] at h
  cases hb : b (radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree) r)
  · exact Or.inr (by simpa only [hb, radiusFarCondition] using h)
  · exact Or.inl (by simpa only [hb, radiusFarCondition] using h)

#print axioms PreparedPoleBand_w.physicalRadiusFamily
#print axioms PreparedPoleBand_w.radiusSubdivision
#print axioms PreparedPoleBand_w.far_piece_alternatives

end Hilbert16.ScalarSubdivision
