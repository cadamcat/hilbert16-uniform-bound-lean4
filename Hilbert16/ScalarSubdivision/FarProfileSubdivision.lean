import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.FarProfileBounds
import Hilbert16.ScalarSubdivision.PhysicalNumeratorCuts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedNumerators
import Hilbert16.ScalarSubdivision.PreparedPoleExtraction
import Hilbert16.ScalarSubdivision.PreparedProfileBounds
import Hilbert16.ScalarSubdivision.PreparedRadiusCuts
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # A common tolerance for the finite physical far subdivision -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def PreparedPoleBand.FarProfilesSmall (E : PreparedPoleBand f F j i earlier)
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
theorem PreparedPoleBand.far_profile_subdivision_above (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (lower : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H δ : ℝ, lower < H ∧ 1 < H ∧ 0 < δ ∧
      ∀ (c : OpenStratifiedClockCell E.preparation)
        (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
          (max f.totalDegree g.totalDegree))) → Bool),
        (∃ r, ∀ v ∈ E.preparation.cell c.val, poleBandCoefficients f F j i r v ≠ 0) →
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

theorem PreparedPoleBand.far_profile_subdivision (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H δ : ℝ, 1 < H ∧ 0 < δ ∧
      ∀ (c : OpenStratifiedClockCell E.preparation)
        (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
          (max f.totalDegree g.totalDegree))) → Bool),
        (∃ r, ∀ v ∈ E.preparation.cell c.val, poleBandCoefficients f F j i r v ≠ 0) →
        ∃ D : ScalarPieceSubdivision (farRadiusPiece _ (E.physicalRadiusFamily P c) H b),
          ∀ k, ∃ r,
            D.piece k = dominantNumeratorPiece _ (E.farNumeratorFamily P c H b) δ r ∧
            ∀ x ∈ (D.piece k).region, E.FarProfilesSmall P c b r ε x := by
  obtain ⟨H, δ, _, hH, hδ, hD⟩ := E.far_profile_subdivision_above P hpos 0 hε
  exact ⟨H, δ, hH, hδ, hD⟩

#print axioms PreparedPoleBand.far_profile_subdivision_above
#print axioms PreparedPoleBand.far_profile_subdivision

end Hilbert16.ScalarSubdivision
