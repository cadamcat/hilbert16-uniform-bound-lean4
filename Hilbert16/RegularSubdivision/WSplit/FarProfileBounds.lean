import Hilbert16.RegularSubdivision.WSplit.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.FarProfileBounds
/-! # Pure profile smallness on the actual far domains -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The pole profiles themselves are smaller than the reciprocal far
factor. This includes dormant zero-displacement poles.
Source: 09-subdivision.tex:204–254. -/
theorem PreparedPoleBand_w.far_pole_profiles_small (E : PreparedPoleBand_w f F j i earlier)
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
  simp only [PreparedPoleBand_w.poleProfiles, poleProfiles_value]
  have hcut := hx.2 (radiusEnumeration (F.degree j.val)
    (max f.totalDegree g.totalDegree) (Sum.inl k))
  simp only [PreparedPoleBand_w.physicalRadiusFamily, Equiv.symm_apply_apply] at hcut
  obtain ⟨hn, hb⟩ := poleProfileValue_far
    ((E.preparation.prepared c.val).coefficient (poleBandRadiusSlot_w f F j m (Sum.inl k))
      (fun l => x (Fin.castAdd 2 l)))
    ((E.preparation.prepared c.val).exponent (poleBandRadiusSlot_w f F j m (Sum.inl k)))
    (poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b k)
    ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val)).positive_clock x hx.1)
    (hpos x hx.1.1) hH (E.radiusScale_nonnegative P c (Sum.inl k) x hx.1) hcut
  rwa [abs_of_nonneg hn]

end Hilbert16.ScalarSubdivision
