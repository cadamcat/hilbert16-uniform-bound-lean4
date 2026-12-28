import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedFarEstimates
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientStrata
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.FarNumerator
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NumeratorSubdivision
import Hilbert16.ScalarSubdivision.PhysicalNumeratorCuts
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedFarEstimates
import Hilbert16.ScalarSubdivision.PreparedNumerators
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Regular numerator families on actual prepared clock pieces -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def PreparedPoleBand_w.physicalNumeratorFamily (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation) :
    PhysicalNumeratorFamily (preparedClockPiece P (E.preparation.definableCell c.val)
      c.property (E.preparation.prepared c.val)) (max f.totalDegree g.totalDegree) where
  coefficient l x := poleBandCoefficients_w f F j i l (clockBasePoint P x)
  definable l := by
    have h := globallySubanalyticOn_comp_tuple P.region_definable (clockInput P)
      (clockInput_definable P) (poleBandCoefficients_definable_w f F j i l)
    apply globallySubanalyticOn_mono h
      (preparedClockPiece P (E.preparation.definableCell c.val) c.property
        (E.preparation.prepared c.val)).region_definable
    intro x hx
    exact ⟨hx.1, E.strata.subset _ (E.preparation.subset c.val hx.2)⟩
  continuous l p := by
    have ha := (E.strata.coefficient_analytic (E.preparation.parent c.val) l).mono
      (E.preparation.subset c.val)
    have ht := analyticOn_open_clock_fiber ha p (c.property p)
    intro z hz
    have hb : Fin.snoc p (P.coordinate (Fin.append p (planeCoordinates z))).1 ∈
        E.preparation.cell c.val := by
      simpa only [clockBasePoint_append] using hz.2
    have hc := (P.coordinate_analytic p z hz.1).continuousAt.fst
    have houter : ContinuousAt
        (fun t : ℝ => poleBandCoefficients_w f F j i l (Fin.snoc p t))
        (P.coordinate (Fin.append p (planeCoordinates z))).1 := (ht _ hb).continuousAt
    have h := houter.comp (f := fun w : Plane =>
      (P.coordinate (Fin.append p (planeCoordinates w))).1) hc
    simpa only [Function.comp_def, clockBasePoint_append] using h.continuousWithinAt

/-- Zero numerators and a uniformly active coefficient are separated on
whole preparation cells before any leading coefficient is divided out. -/
theorem PreparedPoleBand_w.numerator_zero_or_active (E : PreparedPoleBand_w f F j i earlier)
    (c : OpenStratifiedClockCell E.preparation) :
    (∀ l v, v ∈ E.preparation.cell c.val → poleBandCoefficients_w f F j i l v = 0) ∨
      ∃ r, ∀ v ∈ E.preparation.cell c.val, poleBandCoefficients_w f F j i r v ≠ 0 := by
  classical
  by_cases hz : ∀ l v, v ∈ E.preparation.cell c.val → poleBandCoefficients_w f F j i l v = 0
  · exact Or.inl hz
  · right
    push_neg at hz
    obtain ⟨r, v, hv, hr⟩ := hz
    rcases E.preparation.coefficient_zero_or_nonzero c.val r with h | h
    · exact False.elim (hr (h v hv))
    · exact ⟨r, h⟩

def PreparedPoleBand_w.farNumeratorFamily (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (H : ℝ) (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
      (max f.totalDegree g.totalDegree))) → Bool) :
    PhysicalNumeratorFamily (farRadiusPiece _ (E.physicalRadiusFamily P c) H b)
      (max f.totalDegree g.totalDegree) :=
  (E.physicalNumeratorFamily P c).restrict _ (fun _ hx => hx.1)

/-- One constant gives a finite subdivision with a fixed nonzero leading
index on every far chart of every nonzero numerator cell.
Source: 09-subdivision.tex:213–254. -/
theorem PreparedPoleBand_w.far_fixed_leading_subdivision
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation) (H : ℝ), K < H →
      ∀ (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool),
      (∃ r, ∀ v ∈ E.preparation.cell c.val, poleBandCoefficients_w f F j i r v ≠ 0) →
      ∃ D : ScalarPieceSubdivision (farRadiusPiece _ (E.physicalRadiusFamily P c) H b),
        ∀ k, ∃ r, D.piece k = dominantNumeratorPiece _ (E.farNumeratorFamily P c H b) (K / H) r := by
  obtain ⟨K, hK, hdom⟩ := E.far_numerator_dominant P hpos
  refine ⟨K, hK, fun c H hHK b hactive => ?_⟩
  have hcover : ∀ x ∈ (farRadiusPiece _ (E.physicalRadiusFamily P c) H b).region,
      ∃ r, 0 < (E.farNumeratorFamily P c H b).weight r x ∧
        ∀ l, l ≠ r → (E.farNumeratorFamily P c H b).weight l x /
          (E.farNumeratorFamily P c H b).weight r x < K / H := by
    intro x hx
    obtain ⟨r, hr⟩ := hactive
    obtain ⟨s, hs, hb⟩ := hdom c H hHK b x hx ⟨r, hr _ hx.1.2⟩
    exact ⟨s, numeratorTerm_positive _ (hpos x hx.1.1) s hs, hb⟩
  exact ⟨dominantNumeratorSubdivision _ (E.farNumeratorFamily P c H b) (K / H) hcover,
    dominantNumeratorSubdivision_piece _ (E.farNumeratorFamily P c H b) (K / H) hcover⟩

#print axioms PreparedPoleBand_w.physicalNumeratorFamily
#print axioms PreparedPoleBand_w.numerator_zero_or_active
#print axioms PreparedPoleBand_w.far_fixed_leading_subdivision

end Hilbert16.ScalarSubdivision
