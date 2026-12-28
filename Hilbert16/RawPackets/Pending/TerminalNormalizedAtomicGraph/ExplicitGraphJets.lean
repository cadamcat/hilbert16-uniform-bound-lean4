import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
/-! # Every finite old independent jet on an explicit terminal graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def terminalGraphJet {a d calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (f : Fin d → CallFreeTerminalExpression a) :
    List (Fin a) → TerminalExpression P → TerminalExpression P
  | [], e => e
  | i :: word, e => terminalGraphPartial f i (terminalGraphJet f word e)

theorem terminalGraphJet_regular {a d calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (f : Fin d → CallFreeTerminalExpression a) (word : List (Fin a)) (e : TerminalExpression P)
    (x : Space a) (hf : ∀ j, (f j).RegularAt x) (he : e.RegularAt (terminalGraphLift f x)) :
    (terminalGraphJet f word e).RegularAt (terminalGraphLift f x) := by
  induction word with
  | nil => exact he
  | cons i rest ih => exact terminalGraphPartial_regular f i _ x hf ih

/-- Iterated graph differentiation keeps all chain terms on the original
open independent argument set. No relation holding only at selected anchors
is used to differentiate the old transfer.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem terminalGraphJet_eval {a d calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (f : Fin d → CallFreeTerminalExpression a) (word : List (Fin a)) (e : TerminalExpression P)
    (U : Set (Space a)) (hU : IsOpen U) (hf : ∀ x ∈ U, ∀ j, (f j).RegularAt x)
    (he : ∀ x ∈ U, e.RegularAt (terminalGraphLift f x)) :
    ∀ x ∈ U, (terminalGraphJet f word e).eval (terminalGraphLift f x) =
      independentJet word (fun y => e.eval (terminalGraphLift f y)) x := by
  induction word with
  | nil => intro x hx; rfl
  | cons i rest ih =>
      intro x hx
      have hnear : (fun y => (terminalGraphJet f rest e).eval (terminalGraphLift f y)) =ᶠ[𝓝 x]
          independentJet rest (fun y => e.eval (terminalGraphLift f y)) :=
        Filter.Eventually.mono (hU.mem_nhds hx) fun y hy => ih y hy
      change (terminalGraphPartial f i (terminalGraphJet f rest e)).eval _ = _
      rw [terminalGraphPartial_eval f i _ x (hf x hx)
        (terminalGraphJet_regular f rest e x (hf x hx) (he x hx)), hnear.fderiv_eq]
      rfl

end Hilbert16.RawPackets
