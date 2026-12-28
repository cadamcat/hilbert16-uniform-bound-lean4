import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame

/-!
# `AnnulusForm.FitsFrame`

One declaration of `Hilbert16.Blueprint.Terminal.Smallness`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

def AnnulusForm.FitsFrame {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (F : TerminalAnalyticFrame) : Prop :=
  N.profiles.FitsFrame F ∧ N.factor.FitsFrame F ∧ N.clockPower ∈ F.clockPowers ∧
    N.statePower ∈ F.statePowers ∧
    (N.statePower = 1 → N.clockPower = 0 → ∀ x ∈ P.region, ∀ j,
      N.profiles.clockPower j ≠ 0 → F.rateMargin ≤
        |(N.profiles.clockPower j : ℝ) + (N.profiles.statePower j : ℝ) *
          N.amplitude (fun i => x (Fin.castAdd 2 i))|)
