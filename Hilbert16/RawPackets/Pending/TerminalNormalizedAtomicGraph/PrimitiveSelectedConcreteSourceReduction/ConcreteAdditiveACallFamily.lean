import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteCallSources
/-! # Concrete plans on the selected additive calls

The first endpoint contributes no call when it is finite, and one stable
residual call when it is large. The middle call is appended next. A large
last endpoint appends its own residual call. Graph extensions keep these
plans because `terminalExtendCall` does not change the primitive.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871;
04-calculus.tex:95–158.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

theorem empty_earlier_plan {a d : ℕ} (P : Fin 0 → PrimitiveCall (a + d)) :
    ∀ j, PrimitiveLibraryConcretePlanSources (P j).primitive.library :=
  fun j => nomatch j

/-- Finite packed branch. Extend the appended family, then read each library
off the old call or the new source. -/
theorem finite_branch_packed_plan {a d b calls : ℕ}
    (P : Fin calls → PrimitiveCall (a + d)) (source : PrimitiveCall b)
    (hold : ∀ j, PrimitiveLibraryConcretePlanSources (P j).primitive.library)
    (hnew : PrimitiveLibraryConcretePlanSources source.primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (terminalExtendCall 1 (terminalAppendedCallFamily P source j)).primitive.library :=
  fun j => concretePlan_extendCall 1 (terminalAppendedCallFamily P source j)
    (concretePlan_appendedCalls P source hold hnew j)

end Hilbert16.RawPackets
