import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame

/-!
# `ScalarProfiles.FitsFrame`

One declaration of `Hilbert16.Blueprint.Terminal.Smallness`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

def ScalarProfiles.FitsFrame {a : ℕ} (P : ScalarProfiles a) (F : TerminalAnalyticFrame) : Prop :=
  P.count ≤ F.profileCountBound ∧
    ∀ j, (P.clockPower j, P.statePower j) ∈ F.profilePowers
