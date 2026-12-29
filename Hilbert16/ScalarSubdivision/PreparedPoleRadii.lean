import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.PreparedZeroPatterns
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

end Hilbert16.ScalarSubdivision
