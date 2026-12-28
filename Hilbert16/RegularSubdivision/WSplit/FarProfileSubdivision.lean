import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.FarProfileBounds
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedFarEstimates
import Hilbert16.RegularSubdivision.WSplit.PreparedNumerators
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleExtraction
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedProfileBounds
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.PreparedRatioProfiles
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FarProfileSubdivision
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PhysicalNumeratorCuts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedPoleExtraction
import Hilbert16.ScalarSubdivision.PreparedProfileBounds
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # A common tolerance for the finite physical far subdivision -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def PreparedPoleBand_w.FarProfilesSmall (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
      (max f.totalDegree g.totalDegree))) → Bool)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (ε : ℝ) (x : Space (a + 2)) : Prop :=
  let p := fun l => x (Fin.castAdd 2 l)
  let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)).coordinate x).1
  (∀ k, |(E.poleProfiles c.val
    (poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b)).value
      p τ (P.coordinate x).2 k| < ε) ∧
    ∀ k, |(E.numeratorProfiles c.val r).value p τ (P.coordinate x).2 k| < ε

/-- Profile exponents and the entire preparation are fixed before the
far factor is chosen. One far factor gives the prescribed pure-profile
tolerance on all cells, extraction alternatives, and nonzero numerator
pieces, retaining actual finite physical subdivisions and frontiers.
Source: 09-subdivision.tex:233–254. -/
theorem PreparedPoleBand_w.far_profile_subdivision_above (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (lower : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H δ : ℝ, lower < H ∧ 1 < H ∧ 0 < δ ∧
      ∀ (c : OpenStratifiedClockCell E.preparation)
        (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
          (max f.totalDegree g.totalDegree))) → Bool),
        (∃ r, ∀ v ∈ E.preparation.cell c.val, poleBandCoefficients_w f F j i r v ≠ 0) →
        ∃ D : ScalarPieceSubdivision (farRadiusPiece _ (E.physicalRadiusFamily P c) H b),
          ∀ k, ∃ r,
            D.piece k = dominantNumeratorPiece _ (E.farNumeratorFamily P c H b) δ r ∧
            ∀ x ∈ (D.piece k).region, E.FarProfilesSmall P c b r ε x := by
  obtain ⟨K, hK, hcover⟩ := E.far_fixed_leading_subdivision P hpos
  obtain ⟨U, hU, hnum⟩ := E.far_numerator_profiles_small P hpos
  let H := max lower (max K ((U ^ 2 * K + 1) / ε)) + 1
  let δ := K / H
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hlower : lower < H := by
    dsimp only [H]
    linarith [le_max_left lower (max K ((U ^ 2 * K + 1) / ε))]
  have hmax : max K ((U ^ 2 * K + 1) / ε) < H := by
    dsimp only [H]
    linarith [le_max_right lower (max K ((U ^ 2 * K + 1) / ε))]
  have hKH : K < H := (le_max_left _ _).trans_lt hmax
  have hH : 1 < H := hK.trans_lt hKH
  have hHpos : 0 < H := zero_lt_one.trans hH
  have hroom : (U ^ 2 * K + 1) / ε < H := (le_max_right _ _).trans_lt hmax
  have hroom' : U ^ 2 * K + 1 < H * ε := (div_lt_iff₀ hε).mp hroom
  have hpole : 1 / H < ε := (div_lt_iff₀ hHpos).mpr
    (by linarith [mul_nonneg (sq_nonneg U) hKpos.le])
  have hnumerator : U ^ 2 * δ < ε := by
    dsimp only [δ]
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hHpos).mpr (by linarith)
  refine ⟨H, δ, hlower, hH, div_pos hKpos hHpos, fun c b hactive => ?_⟩
  obtain ⟨D, hD⟩ := hcover c H hKH b hactive
  refine ⟨D, fun k => ?_⟩
  obtain ⟨r, hr⟩ := hD k
  refine ⟨r, hr, fun x hx => ?_⟩
  rw [hr] at hx
  constructor
  · intro l
    exact (E.far_pole_profiles_small P hpos c hHpos b x hx.1 l).trans hpole
  · intro l
    exact (hnum c H δ b r x hx l).trans hnumerator

theorem PreparedPoleBand_w.far_profile_subdivision (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H δ : ℝ, 1 < H ∧ 0 < δ ∧
      ∀ (c : OpenStratifiedClockCell E.preparation)
        (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
          (max f.totalDegree g.totalDegree))) → Bool),
        (∃ r, ∀ v ∈ E.preparation.cell c.val, poleBandCoefficients_w f F j i r v ≠ 0) →
        ∃ D : ScalarPieceSubdivision (farRadiusPiece _ (E.physicalRadiusFamily P c) H b),
          ∀ k, ∃ r,
            D.piece k = dominantNumeratorPiece _ (E.farNumeratorFamily P c H b) δ r ∧
            ∀ x ∈ (D.piece k).region, E.FarProfilesSmall P c b r ε x := by
  obtain ⟨H, δ, _, hH, hδ, hD⟩ := E.far_profile_subdivision_above P hpos 0 hε
  exact ⟨H, δ, hH, hδ, hD⟩

#print axioms PreparedPoleBand_w.far_profile_subdivision_above
#print axioms PreparedPoleBand_w.far_profile_subdivision

end Hilbert16.ScalarSubdivision
