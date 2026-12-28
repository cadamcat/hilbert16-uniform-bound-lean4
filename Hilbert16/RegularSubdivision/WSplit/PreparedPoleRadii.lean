import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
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
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedPoleRadii
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.PreparedZeroPatterns
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Active radii and their pure scales in prepared physical charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {a m : ℕ} {g : PolyFamily_w (a + 1)}
    {f : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def poleBandRadiusSlot_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F) (m : ℕ)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) :
    Fin (poleBandDataCount_w f F j m) :=
  Fin.castAdd (max f.totalDegree g.totalDegree + 1 +
    (F.degree j.val + (F.degree j.val + (3 + m))))
      (radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree) r)

theorem poleBandJointData_radius_w
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (v : Space (a + 1)) :
    poleBandJointData_w f F j i earlier (poleBandRadiusSlot_w f F j m r) v =
      radiusFamily (poleBandDisplacement_w F j i) (poleBandCoefficients_w f F j i) r v := by
  simp only [poleBandJointData_w, poleBandRadiusSlot_w, jointRadiusData, Fin.append_left,
    Equiv.symm_apply_apply]

def PreparedPoleBand_w.radiusScale (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (p : Space a) (τ : ℝ) : ℝ :=
  (E.preparation.prepared c).coefficient (poleBandRadiusSlot_w f F j m r) p *
    Real.rpow τ ((E.preparation.prepared c).exponent (poleBandRadiusSlot_w f F j m r) : ℝ)

/-- Every radius is either identically dormant or strictly positive on
its prepared cell, so subsequent divisions use only active radii. -/
theorem PreparedPoleBand_w.radius_status (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) :
    (∀ v ∈ E.preparation.cell c,
      radiusFamily (poleBandDisplacement_w F j i) (poleBandCoefficients_w f F j i) r v = 0) ∨
    (∀ v ∈ E.preparation.cell c,
      0 < radiusFamily (poleBandDisplacement_w F j i) (poleBandCoefficients_w f F j i) r v) := by
  have h := PreparedFamily.datum_zero_or_nonzero (E.preparation.prepared c)
    (poleBandRadiusSlot_w f F j m r)
  simp only [poleBandJointData_radius_w] at h
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (fun v hv => lt_of_le_of_ne
      (radiusFamily_nonnegative _ _ r v) (Ne.symm (h v hv)))

variable {d : ℕ} {A : PolynomialFieldFamily d a}

/-- One constant compares every radius to its pure monomial scale in
the actual recentered physical clock, on every coefficient stratum.
Source: 09-subdivision.tex:187–204. -/
theorem PreparedPoleBand_w.radius_comparison (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation)
      (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) x,
      x ∈ preparedClockRegion P (E.preparation.cell c.val) →
      let scale := E.radiusScale c.val r (fun k => x (Fin.castAdd 2 k))
        ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
          (E.preparation.prepared c.val)).coordinate x).1
      let radius := radiusFamily (poleBandDisplacement_w F j i) (poleBandCoefficients_w f F j i)
        r (clockBasePoint P x)
      K⁻¹ * scale ≤ radius ∧ radius ≤ K * scale := by
  obtain ⟨K, hK, hb⟩ := StratifiedPreparation.pure_comparison E.preparation
  refine ⟨K, hK, fun c r x hx => ?_⟩
  have hn : 0 ≤ poleBandJointData_w f F j i earlier (poleBandRadiusSlot_w f F j m r)
      (clockBasePoint P x) := by
    rw [poleBandJointData_radius_w]
    exact radiusFamily_nonnegative _ _ r _
  have h := hb c.val (poleBandRadiusSlot_w f F j m r) (clockBasePoint P x) hx.2 hn
  rw [poleBandJointData_radius_w, preparedClockPiece_pureRepresentative P
    (E.preparation.definableCell c.val) c.property (E.preparation.prepared c.val)
      (poleBandRadiusSlot_w f F j m r) x hx] at h
  exact h

#print axioms PreparedPoleBand_w.radius_status
#print axioms PreparedPoleBand_w.radius_comparison

end Hilbert16.ScalarSubdivision
