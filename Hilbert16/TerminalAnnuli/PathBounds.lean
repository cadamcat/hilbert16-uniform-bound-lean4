import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ActualDisplacement
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.FactorLipschitz
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Annulus bounds along actual paths in logarithmic clock time

Along an actual path inside the annulus, the logarithmic profiles of the
clock-time state function are the actual profile values, so they are below
`ε`, their factor arguments lie in the inner factor ball, and the factor
differs from one by less than `ε`, at every clock value of the path.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The clock-time profiles at a path point are the actual profiles. -/
theorem traj_profiles_eq (P : ScalarIdentityPiece A) {ε : ℝ} (N : AnnulusForm P ε)
    (V : PolynomialVectorField) (γ : ℝ → Plane) (σ : ℚ) (hσ : σ = 1 ∨ σ = -1) (W : ℝ → ℝ)
    (s : ℝ) (hs : Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hW : W ((σ : ℝ) * logClockAlong P V γ s) = logStateAlong P V γ s) :
    logTrajProfiles (fun j => σ * N.profiles.clockPower j) N.profiles.statePower
      (annulusChi N (A.parameter V)) ((σ : ℝ) * logClockAlong P V γ s)
      (W ((σ : ℝ) * logClockAlong P V γ s)) =
      N.profiles.value (A.parameter V) (chartAlong P V γ s).1 (chartAlong P V γ s).2 := by
  have hσ2 : (σ : ℝ) * σ = 1 := by rcases hσ with h | h <;> subst h <;> norm_num
  have hτ : 0 < (chartAlong P V γ s).1 := P.positive_clock _ hs
  have hu : 0 < (chartAlong P V γ s).2 := N.positive_state _ hs
  funext j
  rw [hW]
  simp only [logTrajProfiles, annulusChi]
  rw [profiles_value_eq_exp N.profiles _ _ _ hτ hu j]
  congr 2
  push_cast
  calc (σ : ℝ) * (N.profiles.clockPower j : ℝ) * ((σ : ℝ) * logClockAlong P V γ s) +
      (N.profiles.statePower j : ℝ) * logStateAlong P V γ s =
      ((σ : ℝ) * σ) * ((N.profiles.clockPower j : ℝ) * logClockAlong P V γ s) +
      (N.profiles.statePower j : ℝ) * logStateAlong P V γ s := by ring
    _ = _ := by rw [hσ2, one_mul]; rfl

/-- The annulus bounds at a region point, in terms of the actual profiles. -/
theorem annulus_bounds_at (P : ScalarIdentityPiece A) {ε : ℝ} (N : AnnulusForm P ε)
    (V : PolynomialVectorField) (z : Plane)
    (hz : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region) :
    (∀ j, |N.profiles.value (A.parameter V)
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).1
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).2 j| < ε) ∧
      complexify (N.factor.arguments (A.parameter V) (N.profiles.value (A.parameter V)
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).1
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).2) 0) ∈
        ball N.factor.center N.factor.radius ∧
      |N.factor.value (A.parameter V) (N.profiles.value (A.parameter V)
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).1
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).2) 0 - 1| < ε := by
  have h := N.bounds _ hz
  simp only [append_castAdd_param] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  have h4 := abs_nonneg (∑ j, (N.profiles.statePower j : ℝ) *
    N.profiles.value (A.parameter V)
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).1
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).2 j *
    fderiv ℝ (fun Y => N.factor.value (A.parameter V) Y 0) (N.profiles.value (A.parameter V)
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).1
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).2) (Pi.single j 1))
  linarith

#print axioms traj_profiles_eq
#print axioms annulus_bounds_at

end Hilbert16.TerminalAnnuli
