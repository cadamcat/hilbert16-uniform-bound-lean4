import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.ComparableCoefficientDefinability
import Hilbert16.RegularSubdivision.WSplit.ComparableMeetingData
import Hilbert16.RegularSubdivision.WSplit.ComparablePoleFreeBins
import Hilbert16.RegularSubdivision.WSplit.ComparableRationalPolynomials
import Hilbert16.RegularSubdivision.WSplit.ComparableStateCharts
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.ScaledPoleGeometry
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.RegularSubdivision.WSplit.TranslatedPoleProducts
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.CenteredRationalBins
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComparableCoefficientDefinability
import Hilbert16.ScalarSubdivision.ComparableZeroSubdivision
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableCoefficients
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
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.ZeroRationalSubdivision
/-! # Separate zero rescaled numerators in actual comparable bins -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- Even when the scale correction cancels the old numerator, the
comparable bin has a finite refinement into zero scalar fields or
everywhere nonzero new numerators. The current clock is retained.
Source: 09-subdivision.tex:271–289,326–340. -/
theorem PreparedPoleBand_w.comparable_zero_or_nonzero_subdivision
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) (center δ : ℝ)
    (hrat : ∀ x ∈ (E.comparableScaledPiece P c hH hpos r).region,
      let S := E.comparableScaledPiece P c hH hpos r
      S.scalar (fun l => x (Fin.castAdd 2 l)) (S.coordinate x) =
        (E.comparableNumerator c.val r (clockBasePoint S x)).eval (S.coordinate x).2 /
          (E.comparableDenominator c.val r (clockBasePoint S x)).eval (S.coordinate x).2) :
    let B := centeredStateBinPiece (E.comparableScaledPiece P c hH hpos r) center δ
    ∃ D : ScalarPieceSubdivision B, ∀ k,
      (D.piece k).coordinate = B.coordinate ∧ (D.piece k).scalar = B.scalar ∧
      ((∀ x ∈ (D.piece k).region,
        (D.piece k).scalar (fun l => x (Fin.castAdd 2 l)) ((D.piece k).coordinate x) = 0) ∨
      (∀ x ∈ (D.piece k).region,
        E.centeredComparableNumerator c.val r center (clockBasePoint (D.piece k) x) ≠ 0)) := by
  let S := E.comparableScaledPiece P c hH hpos r
  let B := centeredStateBinPiece S center δ
  let V := stateBinMeetingBase S center δ
  have hV := stateBinMeetingBase_definable S center δ
  have hcoeff := E.comparableMeetingBase_polynomials_definable P c hH hpos r center δ
  have hbase : ∀ x ∈ B.region, clockBasePoint B x ∈ V := by
    intro x hx
    rw [centeredStateBinPiece_clockBasePoint]
    exact ⟨x, hx, rfl⟩
  exact exists_zeroOrNonzeroRationalSubdivision B hV
    (E.centeredComparableNumerator c.val r center)
    (E.centeredComparableDenominator c.val r center) hcoeff.1
    (max (max f.totalDegree g.totalDegree) (g.totalDegree + 1))
    (fun v _ => E.centeredComparableNumerator_degree c.val r center v) hbase
    (fun x hx => centeredStateBinPiece_rational_at S (E.comparableNumerator c.val r)
      (E.comparableDenominator c.val r) hrat center δ x hx)

#print axioms PreparedPoleBand_w.comparable_zero_or_nonzero_subdivision

end Hilbert16.ScalarSubdivision
