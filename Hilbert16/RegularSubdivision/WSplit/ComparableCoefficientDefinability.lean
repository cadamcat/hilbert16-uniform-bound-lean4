import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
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
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComparableCoefficientDefinability
import Hilbert16.ScalarSubdivision.ComparableMeetingData
import Hilbert16.ScalarSubdivision.ComparableRationalPolynomials
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinablePolynomialCalculus
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRescaling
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
import Hilbert16.ScalarSubdivision.PreparedInverseClockDefinability
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.RescaledRational
import Hilbert16.ScalarSubdivision.ScaledPoleGeometry
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Definable rational coefficients on actual comparable meeting bases -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- All coefficients of the exact new numerator and denominator are
definable on the actual meeting base, before any normalization divides
by a coefficient. Source: 09-subdivision.tex:278–289,326–340. -/
theorem PreparedPoleBand_w.comparableMeetingBase_polynomials_definable
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) (center δ : ℝ) :
    let B := stateBinMeetingBase (E.comparableScaledPiece P c hH hpos r) center δ
    DefinablePolynomialFamily B (E.centeredComparableNumerator c.val r center) ∧
      DefinablePolynomialFamily B (E.centeredComparableDenominator c.val r center) := by
  let B := stateBinMeetingBase (E.comparableScaledPiece P c hH hpos r) center δ
  let Q := E.preparation.prepared c.val
  let old (v : Space (a + 1)) := PreparedFamily.originalClockPoint Q (Fin.init v) (v (Fin.last a))
  let D (v : Space (a + 1)) := translatedPolynomial (fiberPolynomial_w g (old v))
    ((regularPoleBandCenters_w F j).center i.1 (old v)) (stateSign i.2)
  let N (v : Space (a + 1)) := Polynomial.C (Q.side * v (Fin.last a) / old v (Fin.last a)) *
    poleBandNumerator_w f F j i (old v)
  let scale (v : Space (a + 1)) := E.radiusScale c.val r (Fin.init v) (v (Fin.last a))
  let γ : ℝ := Q.exponent (poleBandRadiusSlot_w f F j m r)
  have hB : GloballySubanalytic B := stateBinMeetingBase_definable _ _ _
  have hdata := E.comparableMeetingBase_data P c hH hpos r center δ
  have hbase : ∀ v ∈ B, old v ∈ E.preparation.cell c.val := fun v hv => (hdata v hv).2.1
  have hroot : ∀ v ∈ B, old v ∈ F.base j.val := fun v hv => (hdata v hv).2.2.1
  have hold : ∀ k, GloballySubanalyticOn B (fun v => old v k) :=
    PreparedFamily.originalClockPoint_definable Q hB hbase
  have hs : GloballySubanalyticOn B scale :=
    PreparedFamily.originalClockPoint_scale_definable Q hB hbase
      (fun v hv => (hdata v hv).1.le) (poleBandRadiusSlot_w f F j m r)
  have ht : GloballySubanalyticOn B (fun v => v (Fin.last a)) := by
    simpa using globallySubanalytic_polynomialGraphOn hB (MvPolynomial.X (Fin.last a))
  have hm : GloballySubanalyticOn B (fun v => Q.side * v (Fin.last a) / old v (Fin.last a)) :=
    globallySubanalyticOn_div (globallySubanalyticOn_const_mul ht Q.side) (hold (Fin.last a))
  have hN : DefinablePolynomialFamily B N :=
    (DefinablePolynomialFamily.C hB hm).mul hB
      ((poleBandNumerator_definable_w f F j i).comp_tuple hB (fun k v => old v k) hold hroot)
  have hD : DefinablePolynomialFamily B D :=
    (translatedFiberPolynomial_definable_w g (F.baseDefinable j.val)
      ((regularPoleBandCenters_w F j).center_definable i.1) (stateSign i.2)).comp_tuple hB
      (fun k v => old v k) hold hroot
  have hNd (v : Space (a + 1)) : (N v).natDegree ≤ max f.totalDegree g.totalDegree :=
    (Polynomial.natDegree_C_mul_le _ _).trans (poleBandNumerator_degree_w f F j i _)
  have hDd (v : Space (a + 1)) : (D v).natDegree ≤ g.totalDegree :=
    (natDegree_translatedPolynomial_le _ _ _).trans (natDegree_fiberPolynomial_le_w g _)
  have hRN : DefinablePolynomialFamily B (E.comparableNumerator c.val r) :=
    hN.rescaledNumerator hB hD _ _ (fun v _ => hNd v) (fun v _ => hDd v) hs γ
  have hRD : DefinablePolynomialFamily B (E.comparableDenominator c.val r) :=
    hD.rescaledDenominator hB _ (fun v _ => hDd v) hs
  have hRNd (v : Space (a + 1)) : (E.comparableNumerator c.val r v).natDegree ≤
      max (max f.totalDegree g.totalDegree) (g.totalDegree + 1) :=
    (natDegree_rescaledNumerator_le _ _ _ _).trans
      (max_le_max (hNd v) (Nat.add_le_add_right (hDd v) 1))
  have hRDd (v : Space (a + 1)) : (E.comparableDenominator c.val r v).natDegree ≤ g.totalDegree :=
    (natDegree_rescaledDenominator_le _ _).trans (hDd v)
  have hc : GloballySubanalyticOn B (fun _ => center) := by
    simpa using globallySubanalytic_polynomialGraphOn hB (MvPolynomial.C center)
  have h1 : GloballySubanalyticOn B (fun _ => (1 : ℝ)) := by
    simpa using globallySubanalytic_polynomialGraphOn hB (MvPolynomial.C 1)
  exact ⟨hRN.translated hB _ (fun v _ => hRNd v) hc h1,
    hRD.translated hB _ (fun v _ => hRDd v) hc h1⟩

#print axioms PreparedPoleBand_w.comparableMeetingBase_polynomials_definable

end Hilbert16.ScalarSubdivision
