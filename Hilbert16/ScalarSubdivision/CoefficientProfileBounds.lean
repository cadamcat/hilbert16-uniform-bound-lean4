import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.FarProfileBounds
import Hilbert16.ScalarSubdivision.NormalizedNumerator
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactInput
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionValues
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Uniform comparison of prepared profiles and actual coefficient ratios -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic argumentCube)

theorem abs_numeratorRatio_weighted {M : ℕ} (c : Fin (M + 1) → ℝ)
    (r l : Fin (M + 1)) {u : ℝ} (hu : 0 < u) :
    |numeratorRatio c r l u| = |c l / c r| * u ^ l.val / u ^ r.val := by
  simp only [numeratorRatio, zpow_sub₀ (ne_of_gt hu), zpow_natCast, zpow_natCast,
    abs_mul, abs_div, abs_pow, abs_pow, abs_of_pos hu]
  ring

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))}

def actualCoefficientMixedRatios (R : ScaledRationalScalarData P M q)
    (r : Fin (M + 1)) (x : Space (a + 2)) :
    Space ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card) :=
  Fin.append
    (fun k => numeratorRatio (fun l => (R.numerator (clockBasePoint P x)).coeff l.val)
      r (nonleadingIndex r k) (P.coordinate x).2)
    (fun k => numeratorRatio (fun l => (R.denominator (clockBasePoint P x)).coeff l.val)
      0 (nonleadingIndex 0 k) (P.coordinate x).2)

theorem preparedNumeratorCoefficient_profile_identity (R : ScaledRationalScalarData P M q)
    (hV : GloballySubanalytic V) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1)) {x : Space (a + 2)}
    (hx : x ∈ preparedClockRegion P V) (k : Fin (Finset.univ.erase r).card) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := ((preparedClockPiece P hV hopen Q).coordinate x).1
    let Y := preparationArguments Q p τ
    numeratorRatio (fun l => (R.numerator (clockBasePoint P x)).coeff l.val)
      r (nonleadingIndex r k) (P.coordinate x).2 =
        (preparedNumeratorCoefficientProfiles R Q r).value p τ (P.coordinate x).2 k *
          (Q.unit (scaledNumeratorSlot M q (nonleadingIndex r k)) Y /
            Q.unit (scaledNumeratorSlot M q r) Y) := by
  dsimp only
  have hc := fun l => preparedScaledNumerator_representation R hV hopen Q hx l
  conv_lhs => arg 1; ext l; rw [hc l]
  exact numeratorProfiles_ratio _ _ r _ _ ((preparedClockPiece P hV hopen Q).positive_clock x hx) k

theorem preparedDenominatorCoefficient_profile_identity (R : ScaledRationalScalarData P M q)
    (hV : GloballySubanalytic V) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V R.preparationData) {x : Space (a + 2)}
    (hx : x ∈ preparedClockRegion P V) (k : Fin (Finset.univ.erase (0 : Fin (q + 1))).card) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := ((preparedClockPiece P hV hopen Q).coordinate x).1
    let Y := preparationArguments Q p τ
    numeratorRatio (fun l => (R.denominator (clockBasePoint P x)).coeff l.val)
      0 (nonleadingIndex 0 k) (P.coordinate x).2 =
        (preparedDenominatorCoefficientProfiles R Q).value p τ (P.coordinate x).2 k *
          (Q.unit (scaledDenominatorSlot M q (nonleadingIndex 0 k)) Y /
            Q.unit (scaledDenominatorSlot M q 0) Y) := by
  dsimp only
  have hc := fun l => preparedScaledDenominator_representation R hV hopen Q hx l
  conv_lhs => arg 1; ext l; rw [hc l]
  exact numeratorProfiles_ratio _ _ 0 _ _ ((preparedClockPiece P hV hopen Q).positive_clock x hx) k

/-- One reciprocal-unit constant controls the entire mixed profile
tuple, uniformly over all selected numerator terms and physical points.
Dormant nonleading coefficients are included.
Source: 09-subdivision.tex:233–254,433–477. -/
theorem preparedCoefficientMixedProfiles_bound (R : ScaledRationalScalarData P M q)
    (hV : GloballySubanalytic V) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V R.preparationData) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : Fin (M + 1)) x, x ∈ preparedClockRegion P V →
      ∀ k : Fin (preparedCoefficientMixedProfiles R Q r).count,
        |(preparedCoefficientMixedProfiles R Q r).value (fun j => x (Fin.castAdd 2 j))
          ((preparedClockPiece P hV hopen Q).coordinate x).1 (P.coordinate x).2 k| ≤
            K ^ 2 * |actualCoefficientMixedRatios R r x k| := by
  obtain ⟨K, hK, hb⟩ := PreparedFamily.unit_bounds Q
  refine ⟨K, hK, fun r x hx k => ?_⟩
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let τ := ((preparedClockPiece P hV hopen Q).coordinate x).1
  let Y := preparationArguments Q p τ
  have hY : Y ∈ argumentCube Q.argumentCount := preparedClockPiece_bounded_arguments P hV hopen Q x hx
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hbound (L U : Fin ((((M + 1) + (q + 1)) + 1) + 1)) (X R : ℝ)
      (hrep : R = X * (Q.unit L Y / Q.unit U Y)) : |X| ≤ K ^ 2 * |R| :=
    pure_profile_bound hKpos (hb L Y hY).1 ((inv_pos.mpr hKpos).trans_le (hb U Y hY).1)
      (hb U Y hY).2 hrep
  dsimp only [preparedCoefficientMixedProfiles, appendScalarProfiles,
    preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles, numeratorProfiles] at k ⊢
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · have h := hbound (scaledNumeratorSlot M q (nonleadingIndex r k)) (scaledNumeratorSlot M q r)
      _ _ (preparedNumeratorCoefficient_profile_identity R hV hopen Q r hx k)
    simpa only [preparedNumeratorCoefficientProfiles, numeratorProfiles, actualCoefficientMixedRatios,
      ScalarProfiles.value, Fin.append_left] using h
  · have h := hbound (scaledDenominatorSlot M q (nonleadingIndex 0 k)) (scaledDenominatorSlot M q 0)
      _ _ (preparedDenominatorCoefficient_profile_identity R hV hopen Q hx k)
    simpa only [preparedDenominatorCoefficientProfiles, numeratorProfiles, actualCoefficientMixedRatios,
      ScalarProfiles.value, Fin.append_right] using h

/-- One actual-ratio tolerance makes every prepared mixed profile small.
Its choice precedes the selected monomial and later physical restriction.
Source: 09-subdivision.tex:243–261,467–477. -/
theorem preparedCoefficientMixedProfiles_small (R : ScaledRationalScalarData P M q)
    (hV : GloballySubanalytic V) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V R.preparationData) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (r : Fin (M + 1)) x, x ∈ preparedClockRegion P V →
      (∀ k, |actualCoefficientMixedRatios R r x k| < μ) →
      ∀ k, |(preparedCoefficientMixedProfiles R Q r).value (fun j => x (Fin.castAdd 2 j))
        ((preparedClockPiece P hV hopen Q).coordinate x).1 (P.coordinate x).2 k| < ε := by
  obtain ⟨K, hK, hb⟩ := preparedCoefficientMixedProfiles_bound R hV hopen Q
  have hKsq : 0 < K ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le hK)
  refine ⟨ε / K ^ 2, div_pos hε hKsq, fun r x hx hsmall k => ?_⟩
  have heq : K ^ 2 * (ε / K ^ 2) = ε := by field_simp
  exact (hb r x hx k).trans_lt ((mul_lt_mul_of_pos_left (hsmall k) hKsq).trans_eq heq)

#print axioms abs_numeratorRatio_weighted
#print axioms preparedNumeratorCoefficient_profile_identity
#print axioms preparedDenominatorCoefficient_profile_identity
#print axioms preparedCoefficientMixedProfiles_bound
#print axioms preparedCoefficientMixedProfiles_small

end Hilbert16.ScalarSubdivision
