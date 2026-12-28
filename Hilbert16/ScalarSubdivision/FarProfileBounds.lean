import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedPoleExtraction
import Hilbert16.ScalarSubdivision.PreparedPoleRadii
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.PreparedRadiusCuts
import Hilbert16.ScalarSubdivision.PreparedRadiusRegularity
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Pure profile smallness on the actual far domains -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem poleProfileValue_far (C : ℝ) (γ : ℚ) (large : Bool) {τ u H : ℝ}
    (hτ : 0 < τ) (hu : 0 < u) (hH : 0 < H)
    (hs : 0 ≤ C * Real.rpow τ (γ : ℝ))
    (hcut : radiusFarCondition H u (C * Real.rpow τ (γ : ℝ)) large) :
    0 ≤ poleProfileValue C γ large τ u ∧ poleProfileValue C γ large τ u < 1 / H := by
  cases large
  · rw [poleProfileValue_small C γ hτ]
    have hfar : H * u < C * Real.rpow τ (γ : ℝ) := hcut
    have hscale : 0 < C * Real.rpow τ (γ : ℝ) := (mul_pos hH hu).trans hfar
    refine ⟨div_nonneg hu.le hscale.le, (div_lt_div_iff₀ hscale hH).mpr ?_⟩
    simpa only [one_mul, mul_one, mul_comm] using hfar
  · rw [poleProfileValue_large]
    have hfar : H * (C * Real.rpow τ (γ : ℝ)) < u := hcut
    refine ⟨div_nonneg hs hu.le, (div_lt_div_iff₀ hu hH).mpr ?_⟩
    simpa only [one_mul, mul_one, mul_comm] using hfar

theorem unit_quotient_bound {K L R : ℝ} (hK : 0 < K)
    (hL : K⁻¹ ≤ L) (hR : R ≤ K) : R / L ≤ K ^ 2 := by
  have hLpos : 0 < L := (inv_pos.mpr hK).trans_le hL
  apply (div_le_iff₀ hLpos).mpr
  have h := mul_le_mul_of_nonneg_left hL (sq_nonneg K)
  have hcancel : K ^ 2 * K⁻¹ = K := by field_simp <;> ring
  rw [hcancel] at h
  exact hR.trans h

/-- Passing from an actual ratio to its pure profile costs only the
common reciprocal bounds for the positive prepared units. Dormant
nonleading coefficients require no extra case.
Source: 09-subdivision.tex:233–254. -/
theorem pure_profile_bound {X R L U K : ℝ} (hK : 0 < K)
    (hL : K⁻¹ ≤ L) (hU0 : 0 < U) (hU : U ≤ K) (hrep : R = X * (L / U)) :
    |X| ≤ K ^ 2 * |R| := by
  have hLpos : 0 < L := (inv_pos.mpr hK).trans_le hL
  have heq : X = R * (U / L) := by rw [hrep]; field_simp <;> ring
  rw [heq, abs_mul, abs_of_pos (div_pos hU0 hLpos)]
  exact (mul_le_mul_of_nonneg_left (unit_quotient_bound hK hL hU) (abs_nonneg R)).trans_eq
    (mul_comm _ _)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The pole profiles themselves are smaller than the reciprocal far
factor. This includes dormant zero-displacement poles.
Source: 09-subdivision.tex:204–254. -/
theorem PreparedPoleBand.far_pole_profiles_small (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
      (max f.totalDegree g.totalDegree))) → Bool) (x : Space (a + 2))
    (hx : x ∈ (farRadiusPiece _ (E.physicalRadiusFamily P c) H b).region)
    (k : Fin (F.degree j.val)) :
    let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val)).coordinate x).1
    |(E.poleProfiles c.val (poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b)).value
      (fun l => x (Fin.castAdd 2 l)) τ (P.coordinate x).2 k| < 1 / H := by
  dsimp only
  simp only [PreparedPoleBand.poleProfiles, poleProfiles_value]
  have hcut := hx.2 (radiusEnumeration (F.degree j.val)
    (max f.totalDegree g.totalDegree) (Sum.inl k))
  simp only [PreparedPoleBand.physicalRadiusFamily, Equiv.symm_apply_apply] at hcut
  obtain ⟨hn, hb⟩ := poleProfileValue_far
    ((E.preparation.prepared c.val).coefficient (poleBandRadiusSlot f F j m (Sum.inl k))
      (fun l => x (Fin.castAdd 2 l)))
    ((E.preparation.prepared c.val).exponent (poleBandRadiusSlot f F j m (Sum.inl k)))
    (poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b k)
    ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val)).positive_clock x hx.1)
    (hpos x hx.1.1) hH (E.radiusScale_nonnegative P c (Sum.inl k) x hx.1) hcut
  rwa [abs_of_nonneg hn]

#print axioms poleProfileValue_far
#print axioms pure_profile_bound
#print axioms PreparedPoleBand.far_pole_profiles_small

end Hilbert16.ScalarSubdivision
