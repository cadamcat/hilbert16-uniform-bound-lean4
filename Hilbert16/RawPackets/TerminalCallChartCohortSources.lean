import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.RawPackets.PrimitiveAdmissionChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
/-! # Chart sources on the libraries of terminal calls

Source: `04-calculus.tex:90–158`; `10-terminal.tex:9–49,846–946`;
`11-counting.tex:315–434`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

/-- Every call retains a chart source on its actual primitive library. -/
def PrimitiveCallsChartCohortSources {D c : ℕ} (Q : Fin c → PrimitiveCall D) : Prop :=
  ∀ q, PrimitiveLibraryChartCohortSources (Q q).primitive.library

/-- Chart sources refer to the call list of the same complete letter system. -/
def TerminalLetterSystemChartCohortSources {p a : ℕ}
    {L : TerminalPresentation (p + 4) a} (T : TerminalLetterSystem L) : Prop :=
  PrimitiveCallsChartCohortSources T.terminal.call

end Hilbert16.RawPackets
