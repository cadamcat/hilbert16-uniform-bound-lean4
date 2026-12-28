import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFiniteExpressionIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PositiveTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
/-! # A positive middle ratio on the actual first transfer-state graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {d calls : ℕ} (P : Fin calls → PrimitiveCall (a + d))

def additiveAMiddleRatioFamily (A : ℝ) : Fin 1 → TerminalExpression P :=
  fun _ => liftCallFreeTerminal P (Fin.castAddEmb d) (additiveAMiddleRatioExpression C A)

def additiveAMiddleRatioBaseGraph (A : ℝ) (G : RegularGraph a d)
    (hbase : G.base ⊆ additiveAMiddleCutDomain C A) : RegularGraph a d :=
  terminalRegularGraphWithin G (firstBlockCLM a d ⁻¹' additiveAMiddleCutDomain C A)
    ((additiveAMiddleCutDomain_open C A).preimage (firstBlockCLM a d).continuous)
    (fun x hx => by simpa only [mem_preimage, terminal_firstBlock_append] using hbase hx)

theorem additiveAMiddleRatioFamily_regular (A : ℝ) (G : RegularGraph a d)
    (hbase : G.base ⊆ additiveAMiddleCutDomain C A)
    (z : Space (a + d)) (hz : z ∈ (additiveAMiddleRatioBaseGraph C A G hbase).ambient) :
    ∀ j, (additiveAMiddleRatioFamily C P A j).RegularAt z :=
  fun _ => (liftCallFreeTerminal_regular _ _ _ _).mpr (additiveAMiddleRatioExpression_regular C A hz.2)

def additiveAMiddleRatioStateGraph (A : ℝ) (hA : 1 < A) (G : RegularGraph a d)
    (hbase : G.base ⊆ additiveAMiddleCutDomain C A) : RegularGraph a (d + 1) := by
  let G₀ := additiveAMiddleRatioBaseGraph C A G hbase
  let f := additiveAMiddleRatioFamily C P A
  let T := terminalExpressionGraphExtension G₀ f (additiveAMiddleRatioFamily_regular C P A G hbase)
  let V := terminalExtensionNewProjection a d 1 ⁻¹' terminalPositiveCone 1
  have hV : IsOpen V := (terminalPositiveCone_open 1).preimage (terminalExtensionNewProjection a d 1).continuous
  apply terminalRegularGraphWithin T V hV
  intro x hx
  change terminalExtensionNewProjection a d 1 (Fin.append x (T.branch x)) ∈ terminalPositiveCone 1
  rw [terminalExpressionGraphExtension_branch, terminalExtensionNewProjection_append]
  intro j
  change 0 < (liftCallFreeTerminal P (Fin.castAddEmb d) (additiveAMiddleRatioExpression C A)).eval
    (Fin.append x (G₀.branch x))
  rw [liftCallFreeTerminal_eval]
  have hfirst : (fun i => Fin.append x (G₀.branch x) ((Fin.castAddEmb d) i)) = x :=
    funext fun i => Fin.append_left _ _ i
  rw [hfirst]
  exact additiveAMiddleRatioExpression_positive C A hA (hbase hx)

theorem additiveAMiddleRatioStateGraph_branch (A : ℝ) (hA : 1 < A) (G : RegularGraph a d)
    (hbase : G.base ⊆ additiveAMiddleCutDomain C A) (x : Space a) :
    (additiveAMiddleRatioStateGraph C P A hA G hbase).branch x =
      Fin.append (G.branch x) (fun _ : Fin 1 => (additiveAMiddleRatioExpression C A).eval x) := by
  change (terminalExpressionGraphExtension (additiveAMiddleRatioBaseGraph C A G hbase)
    (additiveAMiddleRatioFamily C P A) (additiveAMiddleRatioFamily_regular C P A G hbase)).branch x = _
  rw [terminalExpressionGraphExtension_branch]
  congr 1
  funext j
  change (liftCallFreeTerminal P (Fin.castAddEmb d) (additiveAMiddleRatioExpression C A)).eval _ = _
  rw [liftCallFreeTerminal_eval]
  congr 1
  exact funext fun i => Fin.append_left _ _ i

theorem additiveAMiddleRatioStateGraph_finite (A : ℝ) (hA : 1 < A) (G : RegularGraph a d)
    (hbase : G.base ⊆ additiveAMiddleCutDomain C A) (E : Fin d → TerminalExpression P)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (z : Space (a + (d + 1))) (hz : z ∈ (additiveAMiddleRatioStateGraph C P A hA G hbase).ambient) :
    ∀ j, (terminalStateEquationExpressions E (additiveAMiddleRatioFamily C P A) j).RegularAt z ∧
      (terminalStateEquationExpressions E (additiveAMiddleRatioFamily C P A) j).eval z =
        (additiveAMiddleRatioStateGraph C P A hA G hbase).equation z j :=
  terminalStateEquationExpressions_finite (additiveAMiddleRatioBaseGraph C A G hbase) E
    (fun z hz => hE z hz.1) _ (additiveAMiddleRatioFamily_regular C P A G hbase) z hz.1

end Hilbert16.RawPackets
