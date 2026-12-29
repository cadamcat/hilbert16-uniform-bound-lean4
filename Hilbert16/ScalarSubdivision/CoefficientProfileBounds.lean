import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactInput
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionValues
import Hilbert16.ScalarSubdivision.FarProfileBounds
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

end Hilbert16.ScalarSubdivision
