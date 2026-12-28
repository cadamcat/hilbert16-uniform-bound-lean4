import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.PreparedZeroPatterns
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Active radii and their pure scales in prepared physical charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {a m : ℕ} {g : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    {f : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def poleBandRadiusSlot (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F) (m : ℕ)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) :
    Fin (poleBandDataCount f F j m) :=
  Fin.castAdd (max f.totalDegree g.totalDegree + 1 +
    (F.degree j.val + (F.degree j.val + (3 + m))))
      (radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree) r)

theorem poleBandJointData_radius
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (v : Space (a + 1)) :
    poleBandJointData f F j i earlier (poleBandRadiusSlot f F j m r) v =
      radiusFamily (poleBandDisplacement F j i) (poleBandCoefficients f F j i) r v := by
  simp only [poleBandJointData, poleBandRadiusSlot, jointRadiusData, Fin.append_left,
    Equiv.symm_apply_apply]

def PreparedPoleBand.radiusScale (E : PreparedPoleBand f F j i earlier)
    (c : Fin E.preparation.count)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (p : Space a) (τ : ℝ) : ℝ :=
  (E.preparation.prepared c).coefficient (poleBandRadiusSlot f F j m r) p *
    Real.rpow τ ((E.preparation.prepared c).exponent (poleBandRadiusSlot f F j m r) : ℝ)

/-- Every radius is either identically dormant or strictly positive on
its prepared cell, so subsequent divisions use only active radii. -/
theorem PreparedPoleBand.radius_status (E : PreparedPoleBand f F j i earlier)
    (c : Fin E.preparation.count)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) :
    (∀ v ∈ E.preparation.cell c,
      radiusFamily (poleBandDisplacement F j i) (poleBandCoefficients f F j i) r v = 0) ∨
    (∀ v ∈ E.preparation.cell c,
      0 < radiusFamily (poleBandDisplacement F j i) (poleBandCoefficients f F j i) r v) := by
  have h := PreparedFamily.datum_zero_or_nonzero (E.preparation.prepared c)
    (poleBandRadiusSlot f F j m r)
  simp only [poleBandJointData_radius] at h
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (fun v hv => lt_of_le_of_ne
      (radiusFamily_nonnegative _ _ r v) (Ne.symm (h v hv)))

variable {d : ℕ} {A : PolynomialFieldFamily d a}

/-- One constant compares every radius to its pure monomial scale in
the actual recentered physical clock, on every coefficient stratum.
Source: 09-subdivision.tex:187–204. -/
theorem PreparedPoleBand.radius_comparison (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation)
      (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) x,
      x ∈ preparedClockRegion P (E.preparation.cell c.val) →
      let scale := E.radiusScale c.val r (fun k => x (Fin.castAdd 2 k))
        ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
          (E.preparation.prepared c.val)).coordinate x).1
      let radius := radiusFamily (poleBandDisplacement F j i) (poleBandCoefficients f F j i)
        r (clockBasePoint P x)
      K⁻¹ * scale ≤ radius ∧ radius ≤ K * scale := by
  obtain ⟨K, hK, hb⟩ := StratifiedPreparation.pure_comparison E.preparation
  refine ⟨K, hK, fun c r x hx => ?_⟩
  have hn : 0 ≤ poleBandJointData f F j i earlier (poleBandRadiusSlot f F j m r)
      (clockBasePoint P x) := by
    rw [poleBandJointData_radius]
    exact radiusFamily_nonnegative _ _ r _
  have h := hb c.val (poleBandRadiusSlot f F j m r) (clockBasePoint P x) hx.2 hn
  rw [poleBandJointData_radius, preparedClockPiece_pureRepresentative P
    (E.preparation.definableCell c.val) c.property (E.preparation.prepared c.val)
      (poleBandRadiusSlot f F j m r) x hx] at h
  exact h

#print axioms PreparedPoleBand.radius_status
#print axioms PreparedPoleBand.radius_comparison

end Hilbert16.ScalarSubdivision
