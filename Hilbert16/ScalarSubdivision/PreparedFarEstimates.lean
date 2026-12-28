import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.FarNumerator
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedPoleRadii
import Hilbert16.ScalarSubdivision.PreparedRadiusCuts
import Hilbert16.ScalarSubdivision.PreparedRadiusRegularity
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RadiusList
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Uniform far ratios and dominant terms on prepared physical pieces -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand.far_radius_ratios (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation) (H : ℝ), K < H →
      ∀ (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool) x,
      x ∈ (farRadiusPiece _ (E.physicalRadiusFamily P c) H b).region →
      let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
        (E.preparation.prepared c.val)
      0 < (T.coordinate x).2 →
      ∀ r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree),
        let ρ := radiusFamily (poleBandDisplacement F j i) (poleBandCoefficients f F j i)
          r (clockBasePoint P x)
        0 < ρ → ρ / (T.coordinate x).2 < K / H ∨ (T.coordinate x).2 / ρ < K / H := by
  obtain ⟨K, hK, hb⟩ := E.radius_comparison P
  refine ⟨K, hK, fun c H hHK b x hx hu r hρ => ?_⟩
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hHpos : 0 < H := hKpos.trans hHK
  have hs := E.radiusScale_positive P c r x hx.1 hρ
  have hcomp := hb c r x hx.1
  have hlow : E.radiusScale c.val r (fun k => x (Fin.castAdd 2 k))
      ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
        (E.preparation.prepared c.val)).coordinate x).1 ≤
        K * radiusFamily (poleBandDisplacement F j i) (poleBandCoefficients f F j i)
          r (clockBasePoint P x) := by
    have h := mul_le_mul_of_nonneg_left hcomp.1 hKpos.le
    simpa only [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hKpos), one_mul] using h
  rcases E.far_piece_alternatives P c H b x hx r with h | h
  · exact Or.inl (upper_radius_ratio hKpos hHpos hs hcomp.2 h)
  · exact Or.inr (lower_radius_ratio hKpos hHpos hs hlow h)

/-- On every far physical piece one actual nonzero numerator term
dominates all the others; the bound is uniform across coefficient strata.
Source: 09-subdivision.tex:213–223. -/
theorem PreparedPoleBand.far_numerator_dominant (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation) (H : ℝ), K < H →
      ∀ (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool) x,
      x ∈ (farRadiusPiece _ (E.physicalRadiusFamily P c) H b).region →
      let v := clockBasePoint P x
      let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
        (E.preparation.prepared c.val)
      (∃ l, poleBandCoefficients f F j i l v ≠ 0) →
      ∃ r, poleBandCoefficients f F j i r v ≠ 0 ∧ ∀ l, l ≠ r →
        numeratorTerm (fun k => poleBandCoefficients f F j i k v) (T.coordinate x).2 l /
          numeratorTerm (fun k => poleBandCoefficients f F j i k v) (T.coordinate x).2 r < K / H := by
  obtain ⟨K, hK, hb⟩ := E.far_radius_ratios P
  refine ⟨K, hK, fun c H hHK b x hx hn => ?_⟩
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hHpos : 0 < H := hKpos.trans hHK
  have hu : 0 < ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val)).coordinate x).2 := hpos x hx.1.1
  apply exists_dominant_numeratorTerm _ hu (div_pos hKpos hHpos) ((div_lt_one hHpos).mpr hHK) hn
  intro l r hlr hl hr
  let idx : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree) :=
    Sum.inr ⟨(l, r), hlr⟩
  have hρ : 0 < radiusFamily (poleBandDisplacement F j i) (poleBandCoefficients f F j i)
      idx (clockBasePoint P x) :=
    Real.rpow_pos_of_pos (abs_pos.mpr (div_ne_zero hl hr)) _
  exact hb c H hHK b x hx hu idx hρ

#print axioms PreparedPoleBand.far_radius_ratios
#print axioms PreparedPoleBand.far_numerator_dominant

end Hilbert16.ScalarSubdivision
