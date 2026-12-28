import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
/-! # Open independent source domains of finite argument expressions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

def terminalArgumentDomain {D calls k : ℕ} {P : Fin calls → PrimitiveCall D}
    (f : Fin k → TerminalExpression P) (V : Set (Space k)) : Set (Space D) :=
  (⋂ j, {z | (f j).RegularAt z}) ∩ (fun z j => (f j).eval z) ⁻¹' V

/-- Independent source admission is an open condition on the full
regular argument domain, before any state equation is substituted.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778. -/
theorem terminalArgumentDomain_open {D calls k : ℕ} {P : Fin calls → PrimitiveCall D}
    (f : Fin k → TerminalExpression P) {V : Set (Space k)} (hV : IsOpen V) :
    IsOpen (terminalArgumentDomain f V) := by
  let U := ⋂ j, {z | (f j).RegularAt z}
  have hU : IsOpen U := isOpen_iInter_of_finite fun j => terminalExpression_regular_open (f j)
  have hc : ContinuousOn (fun z j => (f j).eval z) U := fun z hz =>
    (continuousAt_pi.mpr fun j => (terminalExpression_regular_neighborhood (f j) z
      (mem_iInter.mp hz j)).2).continuousWithinAt
  exact hc.isOpen_inter_preimage hU hV

end Hilbert16.RawPackets
