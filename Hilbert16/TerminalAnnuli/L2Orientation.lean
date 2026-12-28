import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.L2LogBase
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogTransfer
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Orientation split of actual subarcs

Along a scalar subarc the signed clock is strictly monotone, so its values
at the two ends are strictly ordered one way or the other. Increasing
signed clocks use the atlas letters; decreasing ones use the negated atlas.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The signed clock at the ends of a subarc is strictly ordered. -/
theorem subarc_orientation (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish) :
    (C.sign : ℝ) * logClockAlong P V curve start <
      (C.sign : ℝ) * logClockAlong P V curve finish ∨
    (C.sign : ℝ) * logClockAlong P V curve finish <
      (C.sign : ℝ) * logClockAlong P V curve start := by
  obtain ⟨W, hmono, _, _⟩ := path_log_clock_signed P N hm hc V hV curve h.ordered
    (fun s _ => h.solution s)
    (fun s hs => h.admissible s hs) C.sign C.sign_cases
  rcases hmono with hinc | hdec
  · left
    exact hinc (left_mem_Icc.mpr h.ordered.le) (right_mem_Icc.mpr h.ordered.le)
      h.ordered
  · right
    exact hdec (left_mem_Icc.mpr h.ordered.le) (right_mem_Icc.mpr h.ordered.le)
      h.ordered

#print axioms subarc_orientation

end Hilbert16.TerminalAnnuli
