import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.NestedGraphDerivative
/-! # Every finite old derivative after an explicit graph extension -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

def terminalNestedGraphJet {a d r calls : ℕ} {P : Fin calls → PrimitiveCall ((a + d) + r)}
    (H : Fin a → Fin d → CallFreeTerminalExpression (a + d))
    (f : Fin r → CallFreeTerminalExpression (a + d)) : List (Fin a) → TerminalExpression P → TerminalExpression P
  | [], e => e
  | i :: word, e => terminalNestedGraphPartial H f i (terminalNestedGraphJet H f word e)

theorem terminalNestedGraphJet_regular {a d r calls : ℕ} {P : Fin calls → PrimitiveCall ((a + d) + r)}
    (H : Fin a → Fin d → CallFreeTerminalExpression (a + d))
    (f : Fin r → CallFreeTerminalExpression (a + d)) (word : List (Fin a)) (e : TerminalExpression P)
    (z : Space ((a + d) + r)) (hH : ∀ i j, (H i j).RegularAt (firstBlockCLM (a + d) r z))
    (hf : ∀ j, (f j).RegularAt (firstBlockCLM (a + d) r z)) (he : e.RegularAt z) :
    (terminalNestedGraphJet H f word e).RegularAt z := by
  induction word with
  | nil => exact he
  | cons i rest ih => exact terminalNestedGraphPartial_regular H f i _ z (hH i) hf ih

/-- Recursion retains every implicit and explicit chain term in a finite
expression for each requested old independent word. No common derivative
bound or common start over all words is asserted.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem terminalNestedGraphJet_eval {a d r calls : ℕ} {P : Fin calls → PrimitiveCall ((a + d) + r)}
    (g : Space a → Space d) (H : Fin a → Fin d → CallFreeTerminalExpression (a + d))
    (f : Fin r → CallFreeTerminalExpression (a + d)) (word : List (Fin a)) (e : TerminalExpression P)
    (U : Set (Space a)) (hU : IsOpen U) (hg : AnalyticOnNhd ℝ g U)
    (hHreg : ∀ x ∈ U, ∀ i j, (H i j).RegularAt (terminalBranchLift g x))
    (hH : ∀ x ∈ U, ∀ i j, (H i j).eval (terminalBranchLift g x) = fderiv ℝ g x (Pi.single i 1) j)
    (hf : ∀ x ∈ U, ∀ j, (f j).RegularAt (terminalBranchLift g x))
    (he : ∀ x ∈ U, e.RegularAt (terminalGraphLift f (terminalBranchLift g x))) :
    ∀ x ∈ U, (terminalNestedGraphJet H f word e).eval (terminalGraphLift f (terminalBranchLift g x)) =
      independentJet word (fun y => e.eval (terminalGraphLift f (terminalBranchLift g y))) x := by
  induction word with
  | nil => intro x hx; rfl
  | cons i rest ih =>
      intro x hx
      have hnear : (fun y => (terminalNestedGraphJet H f rest e).eval (terminalGraphLift f (terminalBranchLift g y))) =ᶠ[𝓝 x]
          independentJet rest (fun y => e.eval (terminalGraphLift f (terminalBranchLift g y))) :=
        Filter.Eventually.mono (hU.mem_nhds hx) fun y hy => ih y hy
      have hfirst : firstBlockCLM (a + d) r (terminalGraphLift f (terminalBranchLift g x)) =
          terminalBranchLift g x := by
        ext k
        exact Fin.append_left _ _ k
      have hreg : (terminalNestedGraphJet H f rest e).RegularAt (terminalGraphLift f (terminalBranchLift g x)) :=
        terminalNestedGraphJet_regular H f rest e _
          (by rw [hfirst]; exact hHreg x hx) (by rw [hfirst]; exact hf x hx) (he x hx)
      change (terminalNestedGraphPartial H f i (terminalNestedGraphJet H f rest e)).eval _ = _
      rw [terminalNestedGraphPartial_eval g H f i _ x (hg x hx) (hH x hx i) (hf x hx) hreg,
        hnear.fderiv_eq]
      rfl

end Hilbert16.RawPackets
