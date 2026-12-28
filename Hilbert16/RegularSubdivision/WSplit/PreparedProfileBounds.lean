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
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.PreparedRatioProfiles
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FarNumerator
import Hilbert16.ScalarSubdivision.FarProfileBounds
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedNumerator
import Hilbert16.ScalarSubdivision.PhysicalNumeratorCuts
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedNumerators
import Hilbert16.ScalarSubdivision.PreparedProfileBounds
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Uniform pure numerator profile bounds across all prepared cells -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube PreparedFamily)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- One constant compares all pure numerator profiles with the actual
ratios, uniformly over prepared cells and choices of leading term.
Source: 09-subdivision.tex:233–254. -/
theorem PreparedPoleBand_w.numerator_profiles_bound (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation)
      (r : Fin (max f.totalDegree g.totalDegree + 1)) x,
      x ∈ preparedClockRegion P (E.preparation.cell c.val) →
      ∀ k : Fin (E.numeratorProfiles c.val r).count,
      let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
        (E.preparation.prepared c.val)).coordinate x).1
      |(E.numeratorProfiles c.val r).value (fun l => x (Fin.castAdd 2 l)) τ (P.coordinate x).2 k| ≤
        K ^ 2 * |numeratorRatio (fun l => poleBandCoefficients_w f F j i l (clockBasePoint P x))
          r (nonleadingIndex r k) (P.coordinate x).2| := by
  obtain ⟨K, hK, hb⟩ := E.preparation.unit_bounds
  refine ⟨K, hK, fun c r x hx k => ?_⟩
  let Q := E.preparation.prepared c.val
  let p : Space a := fun l => x (Fin.castAdd 2 l)
  let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
  let Y := preparationArguments Q p τ
  have hY : Y ∈ argumentCube Q.argumentCount :=
    preparedClockPiece_bounded_arguments P (E.preparation.definableCell c.val) c.property Q x hx
  have hL := hb c.val (poleBandCoefficientSlot_w f F j m (nonleadingIndex r k)) Y hY
  have hR := hb c.val (poleBandCoefficientSlot_w f F j m r) Y hY
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  exact pure_profile_bound hKpos hL.1 ((inv_pos.mpr hKpos).trans_le hR.1) hR.2
    (E.numerator_profile_identity P c r x hx k)

/-- Fixed-leading physical cuts make every pure numerator profile
small, with a single unit-bound constant for the whole preparation.
Source: 09-subdivision.tex:243–254. -/
theorem PreparedPoleBand_w.far_numerator_profiles_small
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation) (H δ : ℝ)
      (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool)
      (r : Fin (max f.totalDegree g.totalDegree + 1)) x,
      x ∈ (dominantNumeratorPiece _ (E.farNumeratorFamily P c H b) δ r).region →
      ∀ k : Fin (E.numeratorProfiles c.val r).count,
      let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
        (E.preparation.prepared c.val)).coordinate x).1
      |(E.numeratorProfiles c.val r).value (fun l => x (Fin.castAdd 2 l)) τ (P.coordinate x).2 k| <
        K ^ 2 * δ := by
  obtain ⟨K, hK, hb⟩ := E.numerator_profiles_bound P
  refine ⟨K, hK, fun c H δ b r x hx k => ?_⟩
  have hu : 0 < (P.coordinate x).2 := hpos x hx.1.1.1
  have hdom := (dominantNumeratorPiece_ratios _ (E.farNumeratorFamily P c H b) δ r x hx).2
    (nonleadingIndex r k) (nonleadingIndex_ne r k)
  have hratio : |numeratorRatio
      (fun l => poleBandCoefficients_w f F j i l (clockBasePoint P x))
      r (nonleadingIndex r k) (P.coordinate x).2| < δ := by
    rw [abs_numeratorRatio _ r _ hu]
    exact hdom
  exact (hb c r x hx.1.1 k).trans_lt
    (mul_lt_mul_of_pos_left hratio (sq_pos_of_pos (zero_lt_one.trans_le hK)))

#print axioms PreparedPoleBand_w.numerator_profiles_bound
#print axioms PreparedPoleBand_w.far_numerator_profiles_small

end Hilbert16.ScalarSubdivision
