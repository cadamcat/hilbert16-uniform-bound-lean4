import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointArgumentComponents
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointResidualExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointTerminalJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
/-! # Endpoint expressions with projected old arguments and a new state input -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a D calls : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  (P : Fin calls → PrimitiveCall D) (ι : Fin (a + (3 + 2)) ↪ Fin D)

def additiveAProjectedEndpointClock (A : ℝ) (right : Bool) : TerminalExpression P :=
  liftCallFreeTerminal P ι (additiveAExtendedEndpointClockExpression C Fin.elim0 A right)

def additiveAProjectedEndpointParameters (A : ℝ) (right : Bool) :
    Fin (S.ordinaryDimension + S.slow.count + 3) → TerminalExpression P :=
  fun j => liftCallFreeTerminal P ι (additiveAExtendedEndpointParameterExpressions C Fin.elim0 A right j)

def additiveAProjectedEndpointSlow (A : ℝ) (right : Bool) :
    Fin (S.ordinaryDimension + S.slow.count + 2) → TerminalExpression P :=
  fun j => liftCallFreeTerminal P ι (additiveAExtendedEndpointSlowExpressions C Fin.elim0 A right j)

def additiveAProjectedEndpointFinite (A : ℝ) (right : Bool) (v : TerminalExpression P) :
    Fin (S.ordinaryDimension + S.slow.count + 3 + 1) → TerminalExpression P :=
  Fin.cons v (additiveAProjectedEndpointParameters C P ι A right)

def additiveAProjectedEndpointFast (A : ℝ) (right : Bool) (v : TerminalExpression P) :
    Fin ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1) → TerminalExpression P :=
  Fin.snoc (Fin.cons (.inv (additiveAProjectedEndpointClock C P ι A right))
    (additiveAProjectedEndpointSlow C P ι A right)) v

/-- The independent state input is inserted only in its designated slot;
all old coefficient copies and the shift D/T remain separate arguments.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
def additiveAProjectedEndpointResidual (A : ℝ) (right : Bool) (D₀ : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (v : TerminalExpression P) :
    Fin (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1) → TerminalExpression P :=
  Fin.snoc (n := (S.ordinaryDimension + S.slow.count + 2 + 1) + 1)
    (Fin.cons (n := S.ordinaryDimension + S.slow.count + 2 + 1)
      (.add (additiveAProjectedEndpointClock C P ι A right) (.constant (-D₀)))
      (Fin.append (m := S.ordinaryDimension + S.slow.count + 2) (n := 1)
        (additiveAProjectedEndpointSlow C P ι A right)
        (fun _ : Fin 1 => .mul (.constant D₀) (.inv (additiveAProjectedEndpointClock C P ι A right)))))
    (.analytic _ op (additiveAProjectedEndpointFast C P ι A right v))

end Hilbert16.RawPackets
