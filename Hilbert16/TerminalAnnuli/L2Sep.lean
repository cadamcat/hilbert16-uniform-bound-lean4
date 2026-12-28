import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.L2SpecData
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
/-!
# Center separation from the frame rate margin

At an actual region point, the profile rate at the signed amplitude equals,
up to the atlas sign, the framed rate. Hence the frame margin gives separation
of every center chosen as an actual signed amplitude.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The center rate at an actual signed amplitude is the signed framed rate. -/
theorem l2Rate_signedAmp (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (p : Space a) (j : Fin N.profiles.count) :
    l2Rate C N (signedAmp C N p) j =
      (C.sign : ℝ) * (((N.profiles.clockPower j : ℚ) : ℝ) +
        ((N.profiles.statePower j : ℚ) : ℝ) * N.amplitude p) := by
  simp only [l2Rate, signedAmp]
  push_cast
  ring

/-- Separation of the center rates at an actual region point. -/
theorem l2sep_at_region_point (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (hm : N.statePower = 1) (hc : N.clockPower = 0)
    {cs : ℝ} (hcs : 0 ≤ cs)
    (x : Space (a + 2)) (hx : x ∈ P.region)
    (hA : cs ≤ |N.amplitude (fun i => x (Fin.castAdd 2 i))|) :
    ∀ j, l2Margin F cs ≤ |l2Rate C N (signedAmp C N (fun i => x (Fin.castAdd 2 i))) j| := by
  intro j
  have hsign : |(C.sign : ℝ)| = 1 := by
    rcases C.sign_cases with h | h <;> simp [h]
  have h0 := l2_rate_separated N F hfit hm hc hcs x hx hA j
  have heq := l2Rate_signedAmp C N (fun i => x (Fin.castAdd 2 i)) j
  rw [heq, abs_mul, hsign, one_mul]
  exact h0

#print axioms l2sep_at_region_point

end Hilbert16.TerminalAnnuli
