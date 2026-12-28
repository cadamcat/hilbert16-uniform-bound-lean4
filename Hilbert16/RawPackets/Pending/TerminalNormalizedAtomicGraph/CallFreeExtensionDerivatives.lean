import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateDerivatives
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Derivatives of retained call-free argument graph extensions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

def terminalCallFreeExtensionPartials {a d r : ℕ}
    (H : Fin a → Fin d → CallFreeTerminalExpression (a + d))
    (f : Fin r → CallFreeTerminalExpression (a + d)) (i : Fin a) :
    Fin (d + r) → CallFreeTerminalExpression (a + (d + r)) :=
  Fin.append (fun j => liftCallFreeTerminal Fin.elim0 (terminalExtensionOldEmbedding a d r) (H i j))
    (fun j => liftCallFreeTerminal Fin.elim0 (terminalExtensionOldEmbedding a d r) (terminalBranchPartial H i (f j)))

theorem terminalCallFreeExtensionPartials_regular {a d r : ℕ}
    (H : Fin a → Fin d → CallFreeTerminalExpression (a + d))
    (f : Fin r → CallFreeTerminalExpression (a + d)) (z : Space (a + (d + r)))
    (hH : ∀ i j, (H i j).RegularAt (terminalExtensionOldProjection a d r z))
    (hf : ∀ j, (f j).RegularAt (terminalExtensionOldProjection a d r z)) (i : Fin a) (j : Fin (d + r)) :
    (terminalCallFreeExtensionPartials H f i j).RegularAt z := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [terminalCallFreeExtensionPartials, Fin.append_left]
    apply (liftCallFreeTerminal_regular _ _ _ _).mpr
    rw [terminalExtensionOldEmbedding_projection]
    exact hH i k
  · simp only [terminalCallFreeExtensionPartials, Fin.append_right]
    apply (liftCallFreeTerminal_regular _ _ _ _).mpr
    rw [terminalExtensionOldEmbedding_projection]
    exact terminalBranchPartial_regular H i (f k) _ (hH i) (hf k)

/-- Retained branch identities determine all first derivatives of the
actual appended arguments. Restricting the independent ambient does not
change those derivatives on the open old base.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem terminalCallFreeExtensionPartials_derivative {a d r : ℕ}
    (original : RegularGraph a d) (G : RegularGraph a (d + r))
    (H : Fin a → Fin d → CallFreeTerminalExpression (a + d))
    (f : Fin r → CallFreeTerminalExpression (a + d))
    (hbranch : ∀ x, G.branch x = Fin.append (original.branch x)
      (terminalExplicitBranch f (Fin.append x (original.branch x))))
    {x : Space a} (hx : x ∈ G.base) (hxo : x ∈ original.base)
    (hf : ∀ j, (f j).RegularAt (Fin.append x (original.branch x)))
    (hH : ∀ i j, (H i j).eval (Fin.append x (original.branch x)) =
      fderiv ℝ original.branch x (Pi.single i 1) j) (i : Fin a) (j : Fin (d + r)) :
    (terminalCallFreeExtensionPartials H f i j).eval (Fin.append x (G.branch x)) =
      fderiv ℝ G.branch x (Pi.single i 1) j := by
  rw [Hilbert16.TerminalRecords.fderiv_pi_component G.branch x (Pi.single i 1) j
    (fun k => (analyticAt_pi_iff.mp (G.branch_analytic x hx) k).differentiableAt)]
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [terminalCallFreeExtensionPartials, Fin.append_left]
    rw [liftCallFreeTerminal_eval, terminalExtensionOldEmbedding_projection, hbranch,
      terminalExtensionOldProjection_append, hH i k]
    have heq : (fun y => G.branch y (k.castAdd r)) = fun y => original.branch y k := by
      funext y
      rw [hbranch, Fin.append_left]
    rw [heq]
    exact (Hilbert16.TerminalRecords.fderiv_pi_component original.branch x (Pi.single i 1) k
      (fun l => (analyticAt_pi_iff.mp (original.branch_analytic x hxo) l).differentiableAt))
  · simp only [terminalCallFreeExtensionPartials, Fin.append_right]
    rw [liftCallFreeTerminal_eval, terminalExtensionOldEmbedding_projection, hbranch,
      terminalExtensionOldProjection_append]
    have heq : (fun y => G.branch y (k.natAdd d)) =
        fun y => (f k).eval (terminalBranchLift original.branch y) := by
      funext y
      rw [hbranch, Fin.append_right]
      rfl
    rw [heq]
    exact terminalBranchPartial_eval original.branch H i (f k) x (original.branch_analytic x hxo)
      (hH i) (hf k)

end Hilbert16.RawPackets
