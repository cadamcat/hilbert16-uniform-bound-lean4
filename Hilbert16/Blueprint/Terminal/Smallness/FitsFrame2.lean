import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame

/-!
# `ScalarFactor.FitsFrame`

One declaration of `Hilbert16.Blueprint.Terminal.Smallness`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

def ScalarFactor.FitsFrame {a r : ℕ} (P : ScalarFactor a r) (F : TerminalAnalyticFrame) : Prop :=
  P.ordinaryCount + r + 1 ≤ F.argumentCountBound ∧
    P.field.bound ≤ F.analyticBound ∧ F.room ≤ P.radius
