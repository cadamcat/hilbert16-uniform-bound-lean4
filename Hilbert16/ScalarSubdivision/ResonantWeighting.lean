import Hilbert16.ScalarSubdivision.PureStateScaling
import Hilbert16.ScalarSubdivision.ResonanceMargins
/-! # Exact rational weighting at a linear scalar resonance -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def weightedScalarPiece (P : ScalarIdentityPiece A) (α : ℚ) : ScalarIdentityPiece A :=
  pureStateScalingPiece P (fun _ => 1) α
    (by simpa only [MvPolynomial.eval_C] using
      globallySubanalytic_polynomialGraphOn P.region_definable (MvPolynomial.C 1))
    (by intro x hx; exact one_ne_zero)

theorem weightedScalarPiece_coordinate (P : ScalarIdentityPiece A) (α : ℚ)
    (x : Space (a + 2)) :
    (weightedScalarPiece P α).coordinate x =
      ((P.coordinate x).1, (P.coordinate x).2 / Real.rpow (P.coordinate x).1 (α : ℝ)) := by
  simp only [weightedScalarPiece, pureStateScalingPiece_coordinate, one_mul]

theorem weightedScalarPiece_scalar (P : ScalarIdentityPiece A) (α : ℚ)
    (p : Space a) {τ : ℝ} (hτ : 0 < τ) (U : ℝ) :
    (weightedScalarPiece P α).scalar p (τ, U) =
      P.scalar p (τ, Real.rpow τ (α : ℝ) * U) / Real.rpow τ (α : ℝ) - (α : ℝ) * U := by
  simpa only [weightedScalarPiece, one_mul] using
    pureStateScalingPiece_scalar P (fun _ => 1) α _ _ p hτ one_ne_zero U

end Hilbert16.ScalarSubdivision
