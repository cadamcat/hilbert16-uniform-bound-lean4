import Hilbert16.RegularSubdivision.Box.CoefficientAnnulusCoverage
import Hilbert16.ScalarSubdivision.CoefficientProfileBounds
/-! # Complete annuli from actual weighted coefficient ratios -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular RegAnn)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))}

theorem actualCoefficientMixedRatios_small_reg (R : ScaledRationalScalarData P M q)
    (r : Fin (M + 1)) {x : Space (a + 2)} (hu : 0 < (P.coordinate x).2)
    (hzero : (R.denominator (clockBasePoint P x)).coeff 0 = 1) {μ : ℝ}
    (hnum : ∀ k, k ≠ r.val →
      |(R.numerator (clockBasePoint P x)).coeff k / (R.numerator (clockBasePoint P x)).coeff r.val| *
        (P.coordinate x).2 ^ k / (P.coordinate x).2 ^ r.val < μ)
    (hden : ∀ k, 0 < k → k ≤ q →
      |(R.denominator (clockBasePoint P x)).coeff k| * (P.coordinate x).2 ^ k < μ) :
    ∀ k, |actualCoefficientMixedRatios R r x k| < μ := by
  intro k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [actualCoefficientMixedRatios, Fin.append_left, abs_numeratorRatio_weighted _ _ _ hu]
    exact hnum _ (fun heq => nonleadingIndex_ne r k (Fin.ext heq))
  · simp only [actualCoefficientMixedRatios, Fin.append_right, abs_numeratorRatio_weighted _ _ _ hu,
      Fin.val_zero, hzero, div_one, pow_zero]
    apply hden
    · apply Nat.pos_of_ne_zero
      intro heq
      exact nonleadingIndex_ne (0 : Fin (q + 1)) k (Fin.ext heq)
    · exact Nat.le_of_lt_succ (nonleadingIndex (0 : Fin (q + 1)) k).isLt

end Hilbert16.ScalarSubdivision
