import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphEmbeddings
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphPullback
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Finite equations and unchanged call libraries on an implicit graph pullback -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalRecords

variable {a d b r p q : ℕ}

def terminalImplicitCallFamily (P : Fin p → PrimitiveCall (a+d)) (Q : Fin q → PrimitiveCall (b+r))
    (ι : Fin b ↪ Fin (a+d)) : Fin (p+q) → PrimitiveCall (a+(d+r)) :=
  Fin.append (fun j => terminalExtendCall r (P j))
    (fun j => renameCall (Q j) (terminalImplicitInnerEmbedding ι))

theorem terminalImplicitCallFamily_old (P : Fin p → PrimitiveCall (a+d))
    (Q : Fin q → PrimitiveCall (b+r)) (ι : Fin b ↪ Fin (a+d)) (j : Fin p) :
    terminalImplicitCallFamily P Q ι (j.castAdd q) = terminalExtendCall r (P j) := Fin.append_left _ _ j

theorem terminalImplicitCallFamily_inner (P : Fin p → PrimitiveCall (a+d))
    (Q : Fin q → PrimitiveCall (b+r)) (ι : Fin b ↪ Fin (a+d)) (j : Fin q) :
    terminalImplicitCallFamily P Q ι (j.natAdd p) = renameCall (Q j) (terminalImplicitInnerEmbedding ι) :=
  Fin.append_right _ _ j

def terminalImplicitOldExpression {P : Fin p → PrimitiveCall (a+d)}
    (Q : Fin q → PrimitiveCall (b+r)) (ι : Fin b ↪ Fin (a+d)) (e : TerminalExpression P) :
    TerminalExpression (terminalImplicitCallFamily P Q ι) :=
  transportCalls (Fin.castAdd q) (terminalImplicitCallFamily_old P Q ι) (terminalExtendExpression r e)

def terminalImplicitInnerExpression (P : Fin p → PrimitiveCall (a+d))
    {Q : Fin q → PrimitiveCall (b+r)} (ι : Fin b ↪ Fin (a+d)) (e : TerminalExpression Q) :
    TerminalExpression (terminalImplicitCallFamily P Q ι) :=
  transportCalls (Fin.natAdd p) (terminalImplicitCallFamily_inner P Q ι)
    (renameExpression (terminalImplicitInnerEmbedding ι) e)

theorem terminalImplicitOldExpression_eval {P : Fin p → PrimitiveCall (a+d)}
    (Q : Fin q → PrimitiveCall (b+r)) (ι : Fin b ↪ Fin (a+d)) (e : TerminalExpression P)
    (z : Space (a+(d+r))) : (terminalImplicitOldExpression Q ι e).eval z =
      e.eval (terminalExtensionOldProjection a d r z) := by
  rw [terminalImplicitOldExpression,transportCalls_eval,terminalExtendExpression_eval]

theorem terminalImplicitOldExpression_regular {P : Fin p → PrimitiveCall (a+d)}
    (Q : Fin q → PrimitiveCall (b+r)) (ι : Fin b ↪ Fin (a+d)) (e : TerminalExpression P)
    (z : Space (a+(d+r))) : (terminalImplicitOldExpression Q ι e).RegularAt z ↔
      e.RegularAt (terminalExtensionOldProjection a d r z) := by
  rw [terminalImplicitOldExpression,transportCalls_regular,terminalExtendExpression_regular]

theorem terminalImplicitInnerExpression_eval (P : Fin p → PrimitiveCall (a+d))
    {Q : Fin q → PrimitiveCall (b+r)} (ι : Fin b ↪ Fin (a+d)) (e : TerminalExpression Q)
    (z : Space (a+(d+r))) : (terminalImplicitInnerExpression P ι e).eval z =
      e.eval (terminalImplicitGraphProjection (terminalSlotProjection ι) z) := by
  rw [terminalImplicitInnerExpression,transportCalls_eval,renameExpression_eval,
    terminalImplicitInnerEmbedding_projection]

theorem terminalImplicitInnerExpression_regular (P : Fin p → PrimitiveCall (a+d))
    {Q : Fin q → PrimitiveCall (b+r)} (ι : Fin b ↪ Fin (a+d)) (e : TerminalExpression Q)
    (z : Space (a+(d+r))) : (terminalImplicitInnerExpression P ι e).RegularAt z ↔
      e.RegularAt (terminalImplicitGraphProjection (terminalSlotProjection ι) z) := by
  rw [terminalImplicitInnerExpression,transportCalls_regular,renameExpression_regular,
    terminalImplicitInnerEmbedding_projection]

def terminalImplicitEquationExpressions {P : Fin p → PrimitiveCall (a+d)}
    {Q : Fin q → PrimitiveCall (b+r)} (ι : Fin b ↪ Fin (a+d))
    (E : Fin d → TerminalExpression P) (F : Fin r → TerminalExpression Q) :
    Fin (d+r) → TerminalExpression (terminalImplicitCallFamily P Q ι) :=
  Fin.append (fun j => terminalImplicitOldExpression Q ι (E j))
    (fun j => terminalImplicitInnerExpression P ι (F j))

/-- Both complete finite equation families remain literal equations on
the combined independent ambient. All old and new primitive families are
kept separately, with their original kernels and canonical libraries.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778,838–871. -/
theorem terminalImplicitEquationExpressions_finite (G : RegularGraph a d) (H : RegularGraph b r)
    {P : Fin p → PrimitiveCall (a+d)} {Q : Fin q → PrimitiveCall (b+r)}
    (ι : Fin b ↪ Fin (a+d)) (E : Fin d → TerminalExpression P) (F : Fin r → TerminalExpression Q)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hF : ∀ z ∈ H.ambient, ∀ j, (F j).RegularAt z ∧ (F j).eval z = H.equation z j)
    {z : Space (a+(d+r))}
    (hz : z ∈ (terminalImplicitGraphPullback G H (terminalSlotProjection ι)).ambient) :
    ∀ j, (terminalImplicitEquationExpressions ι E F j).RegularAt z ∧
      (terminalImplicitEquationExpressions ι E F j).eval z =
        (terminalImplicitGraphPullback G H (terminalSlotProjection ι)).equation z j := by
  intro j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [terminalImplicitEquationExpressions,Fin.append_left]
    exact ⟨(terminalImplicitOldExpression_regular Q ι (E k) z).mpr (hE _ hz.1 k).1,
      (terminalImplicitOldExpression_eval Q ι (E k) z).trans ((hE _ hz.1 k).2.trans
        (Fin.append_left _ _ k).symm)⟩
  · simp only [terminalImplicitEquationExpressions,Fin.append_right]
    exact ⟨(terminalImplicitInnerExpression_regular P ι (F k) z).mpr (hF _ hz.2 k).1,
      (terminalImplicitInnerExpression_eval P ι (F k) z).trans ((hF _ hz.2 k).2.trans
        (Fin.append_right _ _ k).symm)⟩

end Hilbert16.RawPackets
