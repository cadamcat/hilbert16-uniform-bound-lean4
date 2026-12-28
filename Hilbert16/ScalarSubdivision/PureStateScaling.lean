import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.ScalarSubdivision.PureScaleCalculus
import Hilbert16.ScalarSubdivision.StateScaling
/-! # Physical state scaling by prepared pure monomials -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def pureStateScalingDomain (P : ScalarIdentityPiece A) (C : Space a → ℝ) (γ : ℚ)
    (hC : GloballySubanalyticOn P.region (fun x => C (fun i => x (Fin.castAdd 2 i))))
    (hne : ∀ x ∈ P.region, C (fun i => x (Fin.castAdd 2 i)) ≠ 0) :
    StateScalingDomain P (fun p t => C p * Real.rpow t (γ : ℝ)) where
  region := P.region
  subset := Subset.rfl
  fiber_open := P.region_fiber_open
  definable := P.region_definable
  scale_analytic p z hz := pureScale_analyticAt (C p) (γ : ℝ) (P.positive_clock _ hz)
  scale_definable := globallySubanalyticOn_mul hC
    (globallySubanalyticOn_rpow_rat (by simpa using P.coordinate_definable 0)
      (fun x hx => (P.positive_clock x hx).le) γ)
  scale_nonzero x hx := mul_ne_zero (hne x hx)
    (ne_of_gt (Real.rpow_pos_of_pos (P.positive_clock x hx) _))

def pureStateScalingPiece (P : ScalarIdentityPiece A) (C : Space a → ℝ) (γ : ℚ)
    (hC : GloballySubanalyticOn P.region (fun x => C (fun i => x (Fin.castAdd 2 i))))
    (hne : ∀ x ∈ P.region, C (fun i => x (Fin.castAdd 2 i)) ≠ 0) : ScalarIdentityPiece A :=
  stateScalingPiece P (fun p t => C p * Real.rpow t (γ : ℝ)) (pureStateScalingDomain P C γ hC hne)

theorem pureStateScalingPiece_coordinate (P : ScalarIdentityPiece A) (C : Space a → ℝ) (γ : ℚ)
    (hC : GloballySubanalyticOn P.region (fun x => C (fun i => x (Fin.castAdd 2 i))))
    (hne : ∀ x ∈ P.region, C (fun i => x (Fin.castAdd 2 i)) ≠ 0) (x : Space (a + 2)) :
    (pureStateScalingPiece P C γ hC hne).coordinate x =
      ((P.coordinate x).1, (P.coordinate x).2 /
        (C (fun i => x (Fin.castAdd 2 i)) * Real.rpow (P.coordinate x).1 (γ : ℝ))) := rfl

/-- The comparable-state correction is exactly minus the scale exponent
times the new state. Source: 09-subdivision.tex:271–280. -/
theorem pureStateScalingPiece_scalar (P : ScalarIdentityPiece A) (C : Space a → ℝ) (γ : ℚ)
    (hC : GloballySubanalyticOn P.region (fun x => C (fun i => x (Fin.castAdd 2 i))))
    (hne : ∀ x ∈ P.region, C (fun i => x (Fin.castAdd 2 i)) ≠ 0)
    (p : Space a) {t : ℝ} (ht : 0 < t) (hCp : C p ≠ 0) (z : ℝ) :
    (pureStateScalingPiece P C γ hC hne).scalar p (t, z) =
      P.scalar p (t, C p * Real.rpow t (γ : ℝ) * z) /
        (C p * Real.rpow t (γ : ℝ)) - (γ : ℝ) * z := by
  change P.scalar p (t, C p * Real.rpow t (γ : ℝ) * z) / (C p * Real.rpow t (γ : ℝ)) -
    t * deriv (fun x => C p * Real.rpow x (γ : ℝ)) t / (C p * Real.rpow t (γ : ℝ)) * z = _
  rw [pureScale_logarithmic_derivative hCp ht]

#print axioms pureStateScalingDomain
#print axioms pureStateScalingPiece
#print axioms pureStateScalingPiece_scalar

end Hilbert16.ScalarSubdivision
