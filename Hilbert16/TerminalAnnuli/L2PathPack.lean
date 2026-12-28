import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ClockBounds
import Hilbert16.TerminalAnnuli.L2Orientation
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.LogTransfer
import Hilbert16.TerminalAnnuli.PathBounds
import Hilbert16.TerminalAnnuli.PathClock
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Clock-interval facts of an increasing subarc

For an actual subarc whose signed logarithmic clock increases, the
logarithmic state is a function of the signed clock on the closed clock
interval, with the oriented logarithmic equation, profile bounds and the
factor bounds at every clock value. The factor is rewritten in the form of
a logarithmic spec with the same exponents and analytic field.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Clock-interval facts of a subarc with increasing signed clock. -/
theorem l2_path_pack (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (hε : ε < N.factor.radius / 2)
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hinc : (C.sign : ℝ) * logClockAlong P V curve start <
      (C.sign : ℝ) * logClockAlong P V curve finish) :
    ∃ W : ℝ → ℝ,
      W ((C.sign : ℝ) * logClockAlong P V curve start) = logStateAlong P V curve start ∧
      W ((C.sign : ℝ) * logClockAlong P V curve finish) = logStateAlong P V curve finish ∧
      ∀ ϑ ∈ Icc ((C.sign : ℝ) * logClockAlong P V curve start)
          ((C.sign : ℝ) * logClockAlong P V curve finish),
        HasDerivAt W (signedAmp C N (A.parameter V) *
          clockFactor N (A.parameter V) C.sign W ϑ) ϑ ∧
        (∀ j, |clockProfiles (fun j => ((C.sign * N.profiles.clockPower j : ℚ) : ℝ))
          (fun j => (N.profiles.statePower j : ℝ)) (annulusChi N (A.parameter V)) W ϑ j| < ε) ∧
        |clockFactor N (A.parameter V) C.sign W ϑ - 1| < ε ∧
        |clockFactor N (A.parameter V) C.sign W ϑ - 1| ≤
          (4 * N.factor.field.bound / N.factor.radius) *
          ‖clockProfiles (fun j => ((C.sign * N.profiles.clockPower j : ℚ) : ℝ))
            (fun j => (N.profiles.statePower j : ℝ)) (annulusChi N (A.parameter V)) W ϑ‖ := by
  obtain ⟨W, _, hleft, hder⟩ := path_log_clock_signed P N hm hc V hV curve h.ordered
    (fun s _ => h.solution s) (fun s hs => h.admissible s hs) C.sign C.sign_cases
  have hfacts := path_clock_facts P N hm hc V hV curve h.ordered
    (fun s _ => h.solution s) (fun s hs => h.admissible s hs) C.sign C.sign_cases hε W
    hleft hder
  refine ⟨W, hleft start (left_mem_Icc.mpr h.ordered.le),
    hleft finish (right_mem_Icc.mpr h.ordered.le), fun ϑ hϑ => ?_⟩
  rw [← uIcc_of_le hinc.le] at hϑ
  exact hfacts ϑ hϑ

/-- The oriented clock factor is the factor of a spec with the same data. -/
theorem clockFactor_eq_spec (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    {nL nR : ℕ} (D : LogSpecData nL nR N.profiles.count N.factor.ordinaryCount)
    (hDa : D.a = fun j => C.sign * N.profiles.clockPower j)
    (hDβ : D.β = N.profiles.statePower) (hDF : D.factor = N.factor.field)
    (p : Space a) (W : ℝ → ℝ) (ϑ : ℝ) :
    clockFactor N p C.sign W ϑ =
      D.factor.realValue (Fin.append (Fin.append (N.factor.ordinary p)
        (logTrajProfiles D.a D.β (annulusChi N p) ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ))) := by
  rw [hDa, hDβ, hDF]
  rfl

/-- Normalization of the spec factor at zero profiles. -/
theorem spec_factor_normalized {ε : ℝ} (N : AnnulusForm P ε)
    {nL nR : ℕ} (D : LogSpecData nL nR N.profiles.count N.factor.ordinaryCount)
    (hDF : D.factor = N.factor.field) (p : Space a) :
    D.factor.realValue (Fin.append (Fin.append (N.factor.ordinary p) (0 : Space N.profiles.count))
      (fun _ : Fin 1 => (0 : ℝ))) = 1 := by
  rw [hDF]
  exact N.normalized p

#print axioms l2_path_pack
#print axioms clockFactor_eq_spec
#print axioms spec_factor_normalized

end Hilbert16.TerminalAnnuli
