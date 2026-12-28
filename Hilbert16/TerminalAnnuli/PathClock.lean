import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.ClockBounds
import Hilbert16.TerminalAnnuli.FactorLipschitz
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.PathBounds
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Clock-interval facts of actual paths

For an actual path whose oriented logarithmic clock increases, the clock-time
state function satisfies `W' = A' F` on the whole clock interval, with
profiles below `ε`, factor deviation below `ε`, and factor deviation
dominated by `4B/ρ` times the profile norm.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The factor along clock-time profiles. -/
def clockFactor {ε : ℝ} {P : ScalarIdentityPiece A} (N : AnnulusForm P ε) (p : Space a)
    (σ : ℚ) (W : ℝ → ℝ) (ϑ : ℝ) : ℝ :=
  N.factor.field.realValue (Fin.append (Fin.append (N.factor.ordinary p)
    (clockProfiles (fun j => ((σ * N.profiles.clockPower j : ℚ) : ℝ))
      (fun j => (N.profiles.statePower j : ℝ)) (annulusChi N p) W ϑ)) (fun _ : Fin 1 => (0 : ℝ)))

theorem clockProfiles_eq_traj {ε : ℝ} {P : ScalarIdentityPiece A} (N : AnnulusForm P ε)
    (p : Space a) (σ : ℚ) (W : ℝ → ℝ) (ϑ : ℝ) :
    clockProfiles (fun j => ((σ * N.profiles.clockPower j : ℚ) : ℝ))
      (fun j => (N.profiles.statePower j : ℝ)) (annulusChi N p) W ϑ =
    logTrajProfiles (fun j => σ * N.profiles.clockPower j) N.profiles.statePower
      (annulusChi N p) ϑ (W ϑ) := rfl

/-- Clock-interval facts of an actual path. -/
theorem path_clock_facts (P : ScalarIdentityPiece A) {ε : ℝ} (N : AnnulusForm P ε)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (V : PolynomialVectorField)
    (hV : V.DegreeLE d) (γ : ℝ → Plane) {α β : ℝ} (hαβ : α < β)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (σ : ℚ) (hσ : σ = 1 ∨ σ = -1) (hε : ε < N.factor.radius / 2) (W : ℝ → ℝ)
    (hleft : ∀ s ∈ Icc α β, W ((σ : ℝ) * logClockAlong P V γ s) = logStateAlong P V γ s)
    (hder : ∀ s ∈ Icc α β, HasDerivAt W
        ((σ : ℝ) * N.amplitude (A.parameter V) * N.factor.field.realValue (Fin.append
          (Fin.append (N.factor.ordinary (A.parameter V))
          (logTrajProfiles (fun j => σ * N.profiles.clockPower j) N.profiles.statePower
            (fun j => N.profiles.coefficient j (A.parameter V))
            ((σ : ℝ) * logClockAlong P V γ s) (W ((σ : ℝ) * logClockAlong P V γ s))))
          (fun _ : Fin 1 => (0 : ℝ)))) ((σ : ℝ) * logClockAlong P V γ s)) :
    ∀ ϑ ∈ uIcc ((σ : ℝ) * logClockAlong P V γ α) ((σ : ℝ) * logClockAlong P V γ β),
      HasDerivAt W ((σ : ℝ) * N.amplitude (A.parameter V) * clockFactor N (A.parameter V) σ W ϑ)
        ϑ ∧
      (∀ j, |clockProfiles (fun j => ((σ * N.profiles.clockPower j : ℚ) : ℝ))
        (fun j => (N.profiles.statePower j : ℝ)) (annulusChi N (A.parameter V)) W ϑ j| < ε) ∧
      |clockFactor N (A.parameter V) σ W ϑ - 1| < ε ∧
      |clockFactor N (A.parameter V) σ W ϑ - 1| ≤ (4 * N.factor.field.bound / N.factor.radius) *
        ‖clockProfiles (fun j => ((σ * N.profiles.clockPower j : ℚ) : ℝ))
          (fun j => (N.profiles.statePower j : ℝ)) (annulusChi N (A.parameter V)) W ϑ‖ := by
  intro ϑ hϑ
  set p := A.parameter V with hp
  have hθc : ContinuousOn (fun t => (σ : ℝ) * logClockAlong P V γ t) (Icc α β) := fun s hs =>
    (((annulus_log_dynamics P N hm hc V hV γ s (hγ s hs) (hreg s hs)).1).const_mul
      (σ : ℝ)).continuousAt.continuousWithinAt
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc α β, (σ : ℝ) * logClockAlong P V γ s = ϑ := by
    rcases le_total ((σ : ℝ) * logClockAlong P V γ α) ((σ : ℝ) * logClockAlong P V γ β) with h | h
    · rw [uIcc_of_le h] at hϑ
      exact intermediate_value_Icc hαβ.le hθc hϑ
    · rw [uIcc_of_ge h] at hϑ
      exact intermediate_value_Icc' hαβ.le hθc hϑ
  set Xs := N.profiles.value p (chartAlong P V γ s).1 (chartAlong P V γ s).2 with hXs
  have hX : clockProfiles (fun j => ((σ * N.profiles.clockPower j : ℚ) : ℝ))
      (fun j => (N.profiles.statePower j : ℝ)) (annulusChi N p) W
      ((σ : ℝ) * logClockAlong P V γ s) = Xs := by
    rw [clockProfiles_eq_traj]
    exact traj_profiles_eq P N V γ σ hσ W s (hreg s hs) (hleft s hs)
  obtain ⟨hb1, hb2, hb3⟩ := annulus_bounds_at P N V (γ s) (hreg s hs)
  have hFv : clockFactor N p σ W ((σ : ℝ) * logClockAlong P V γ s) = N.factor.value p Xs 0 := by
    simp only [clockFactor]
    rw [hX]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hder s hs
  · intro j; rw [hX]; exact hb1 j
  · rw [hFv]; exact hb3
  · rw [hFv, hX]
    have hnorm := N.normalized p
    have hXn : ‖Xs‖ < N.factor.radius / 2 := by
      apply (pi_norm_lt_iff (by linarith [N.factor.radius_positive])).mpr
      intro j
      rw [Real.norm_eq_abs]
      exact (hb1 j).trans hε
    have hL := factor_lipschitz_zero N.factor.field N.factor.center N.factor.radius
      N.factor.radius_positive N.factor.larger_room (N.factor.ordinary p) Xs hb2 hXn
    have e1 : N.factor.value p Xs 0 = N.factor.field.realValue (Fin.append (Fin.append
          (N.factor.ordinary p) Xs) (fun _ : Fin 1 => (0 : ℝ))) := rfl
    have e0 : (1 : ℝ) = N.factor.field.realValue (Fin.append (Fin.append
        (N.factor.ordinary p) (0 : Space N.profiles.count)) (fun _ : Fin 1 => (0 : ℝ))) := by
      rw [← hnorm]; rfl
    rw [e1, e0]
    exact hL

#print axioms path_clock_facts

end Hilbert16.TerminalAnnuli
