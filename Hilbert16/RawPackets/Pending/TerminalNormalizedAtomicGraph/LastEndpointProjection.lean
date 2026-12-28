import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
/-! # Exact old endpoint coordinates in the middle output-state graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs

def additiveAMiddleOriginalEmbedding (a r : ℕ) :
    Fin (a + (3 + 2)) ↪ Fin (a + ((((3 + 2) + r) + 1) + 1)) :=
  (terminalExtensionOldEmbedding a (3 + 2) r).trans
    ((terminalExtensionOldEmbedding a ((3 + 2) + r) 1).trans
      (terminalExtensionOldEmbedding a (((3 + 2) + r) + 1) 1))

theorem additiveAMiddleOriginalEmbedding_projection {a r : ℕ}
    (z : Space (a + ((((3 + 2) + r) + 1) + 1))) :
    (fun j => z (additiveAMiddleOriginalEmbedding a r j)) = additiveAMiddleOriginalProjection r z := by
  funext j
  let z₁ := terminalExtensionOldProjection a (((3 + 2) + r) + 1) 1 z
  let z₂ := terminalExtensionOldProjection a ((3 + 2) + r) 1 z₁
  exact (congrFun (terminalExtensionOldEmbedding_projection z)
    (terminalExtensionOldEmbedding a ((3 + 2) + r) 1 (terminalExtensionOldEmbedding a (3 + 2) r j))).trans
      ((congrFun (terminalExtensionOldEmbedding_projection z₁) (terminalExtensionOldEmbedding a (3 + 2) r j)).trans
        (congrFun (terminalExtensionOldEmbedding_projection z₂) j))

def additiveALastOriginalEmbedding (a r b : ℕ) :
    Fin (a + (3 + 2)) ↪ Fin (a + (((((3 + 2) + r) + 1) + 1) + b + 1)) :=
  (additiveAMiddleOriginalEmbedding a r).trans
    ((terminalExtensionOldEmbedding a ((((3 + 2) + r) + 1) + 1) b).trans
      (terminalExtensionOldEmbedding a (((((3 + 2) + r) + 1) + 1) + b) 1))

theorem additiveALastOriginalEmbedding_projection {a r b : ℕ}
    (z : Space (a + (((((3 + 2) + r) + 1) + 1) + b + 1))) :
    (fun j => z (additiveALastOriginalEmbedding a r b j)) = additiveAMiddleOriginalProjection r
      (terminalExtensionOldProjection a ((((3 + 2) + r) + 1) + 1) b
        (terminalExtensionOldProjection a (((((3 + 2) + r) + 1) + 1) + b) 1 z)) := by
  let z₁ := terminalExtensionOldProjection a (((((3 + 2) + r) + 1) + 1) + b) 1 z
  let z₂ := terminalExtensionOldProjection a ((((3 + 2) + r) + 1) + 1) b z₁
  funext j
  exact (congrFun (terminalExtensionOldEmbedding_projection z)
    (terminalExtensionOldEmbedding a ((((3 + 2) + r) + 1) + 1) b (additiveAMiddleOriginalEmbedding a r j))).trans
      ((congrFun (terminalExtensionOldEmbedding_projection z₁) (additiveAMiddleOriginalEmbedding a r j)).trans
        (congrFun (additiveAMiddleOriginalEmbedding_projection z₂) j))

theorem terminalOldProjection_branch {a d r : ℕ} (x : Space a) (v : Space (d + r)) :
    terminalExtensionOldProjection a d r (Fin.append x v) = Fin.append x (firstBlockCLM d r v) := by
  simp [terminalExtensionOldProjection]

/-- The original five endpoint coordinates are retained at every point,
including points outside the eventual admitted tail.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
theorem additiveAMiddleOriginalProjection_branch {a r : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (A : ℝ) (hA : 1 < A)
    (G : RegularGraph a ((((3 + 2) + r) + 1) + 1))
    (f : Fin r → CallFreeTerminalExpression (a + (3 + 2)))
    (hbranch : ∀ x, firstBlockCLM ((3 + 2) + r) 1
      (firstBlockCLM (((3 + 2) + r) + 1) 1 (G.branch x)) =
      Fin.append ((additiveAExtendedEndpointGraph C A hA).branch x)
        (terminalExplicitBranch f (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))))
    (x : Space a) : additiveAMiddleOriginalProjection r (Fin.append x (G.branch x)) =
      Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x) := by
  change terminalExtensionOldProjection a (3 + 2) r
    (terminalExtensionOldProjection a ((3 + 2) + r) 1
      (terminalExtensionOldProjection a (((3 + 2) + r) + 1) 1 (Fin.append x (G.branch x)))) = _
  rw [terminalOldProjection_branch, terminalOldProjection_branch, terminalOldProjection_branch,
    hbranch, terminal_firstBlock_append]

end Hilbert16.RawPackets
