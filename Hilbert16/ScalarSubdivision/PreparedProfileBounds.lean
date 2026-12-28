import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientStrata
import Hilbert16.ScalarSubdivision.FarNumerator
import Hilbert16.ScalarSubdivision.FarProfileBounds
import Hilbert16.ScalarSubdivision.NormalizedNumerator
import Hilbert16.ScalarSubdivision.PhysicalNumeratorCuts
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedNumerators
import Hilbert16.ScalarSubdivision.PreparedRadiusCuts
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Uniform pure numerator profile bounds across all prepared cells -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube PreparedFamily)

theorem StratifiedPreparation.unit_bounds
    {a r N : ℕ} {B : Set (Space (a + 1))} {coefficient : Fin r → Space (a + 1) → ℝ}
    {S : RegularCoefficientStrata B coefficient} {data : Fin N → Space (a + 1) → ℝ}
    (E : StratifiedPreparation S data) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ c i Y, Y ∈ argumentCube (E.prepared c).argumentCount →
      K⁻¹ ≤ (E.prepared c).unit i Y ∧ (E.prepared c).unit i Y ≤ K := by
  classical
  choose K hK hb using (fun c => PreparedFamily.unit_bounds (E.prepared c))
  let M := 1 + ∑ c, K c
  have hnonneg (c : Fin E.count) : 0 ≤ K c := zero_le_one.trans (hK c)
  have hsum : 0 ≤ ∑ c, K c := Finset.sum_nonneg (fun c _ => hnonneg c)
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hKM (c : Fin E.count) : K c ≤ M := by
    have h := Finset.single_le_sum (fun c _ => hnonneg c) (Finset.mem_univ c)
    dsimp [M]
    linarith
  refine ⟨M, hM, fun c i Y hY => ⟨?_, ?_⟩⟩
  · exact (inv_anti₀ (zero_lt_one.trans_le (hK c)) (hKM c)).trans (hb c i Y hY).1
  · exact (hb c i Y hY).2.trans (hKM c)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- One constant compares all pure numerator profiles with the actual
ratios, uniformly over prepared cells and choices of leading term.
Source: 09-subdivision.tex:233–254. -/
theorem PreparedPoleBand.numerator_profiles_bound (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation)
      (r : Fin (max f.totalDegree g.totalDegree + 1)) x,
      x ∈ preparedClockRegion P (E.preparation.cell c.val) →
      ∀ k : Fin (E.numeratorProfiles c.val r).count,
      let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
        (E.preparation.prepared c.val)).coordinate x).1
      |(E.numeratorProfiles c.val r).value (fun l => x (Fin.castAdd 2 l)) τ (P.coordinate x).2 k| ≤
        K ^ 2 * |numeratorRatio (fun l => poleBandCoefficients f F j i l (clockBasePoint P x))
          r (nonleadingIndex r k) (P.coordinate x).2| := by
  obtain ⟨K, hK, hb⟩ := E.preparation.unit_bounds
  refine ⟨K, hK, fun c r x hx k => ?_⟩
  let Q := E.preparation.prepared c.val
  let p : Space a := fun l => x (Fin.castAdd 2 l)
  let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
  let Y := preparationArguments Q p τ
  have hY : Y ∈ argumentCube Q.argumentCount :=
    preparedClockPiece_bounded_arguments P (E.preparation.definableCell c.val) c.property Q x hx
  have hL := hb c.val (poleBandCoefficientSlot f F j m (nonleadingIndex r k)) Y hY
  have hR := hb c.val (poleBandCoefficientSlot f F j m r) Y hY
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  exact pure_profile_bound hKpos hL.1 ((inv_pos.mpr hKpos).trans_le hR.1) hR.2
    (E.numerator_profile_identity P c r x hx k)

/-- Fixed-leading physical cuts make every pure numerator profile
small, with a single unit-bound constant for the whole preparation.
Source: 09-subdivision.tex:243–254. -/
theorem PreparedPoleBand.far_numerator_profiles_small
    (E : PreparedPoleBand f F j i earlier) (P : ScalarIdentityPiece A)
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
      (fun l => poleBandCoefficients f F j i l (clockBasePoint P x))
      r (nonleadingIndex r k) (P.coordinate x).2| < δ := by
    rw [abs_numeratorRatio _ r _ hu]
    exact hdom
  exact (hb c r x hx.1.1 k).trans_lt
    (mul_lt_mul_of_pos_left hratio (sq_pos_of_pos (zero_lt_one.trans_le hK)))

#print axioms StratifiedPreparation.unit_bounds
#print axioms PreparedPoleBand.numerator_profiles_bound
#print axioms PreparedPoleBand.far_numerator_profiles_small

end Hilbert16.ScalarSubdivision
