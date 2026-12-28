import Hilbert16.Blueprint.Systems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitTriangularRegularity
/-! # Actual argument projections for a pullback of regular implicit graphs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a d b r : ℕ}

def terminalGraphArguments (G : RegularGraph a d) (A : Space (a+d) →L[ℝ] Space b)
    (x : Space a) : Space b := A (terminalBranchLift G.branch x)

theorem terminalGraphArguments_analytic (G : RegularGraph a d) (A : Space (a+d) →L[ℝ] Space b) :
    AnalyticOnNhd ℝ (terminalGraphArguments G A) G.base := fun x hx =>
  (A.analyticAt _).comp (terminalBranchLift_analytic G.branch x (G.branch_analytic x hx))

def terminalImplicitGraphBase (G : RegularGraph a d) (H : RegularGraph b r)
    (A : Space (a+d) →L[ℝ] Space b) : Set (Space a) :=
  G.base ∩ (terminalGraphArguments G A) ⁻¹' H.base

theorem terminalImplicitGraphBase_open (G : RegularGraph a d) (H : RegularGraph b r)
    (A : Space (a+d) →L[ℝ] Space b) : IsOpen (terminalImplicitGraphBase G H A) :=
  (terminalGraphArguments_analytic G A).continuousOn.isOpen_inter_preimage G.base_open H.base_open

def terminalImplicitGraphProjection (A : Space (a+d) →L[ℝ] Space b) :
    Space (a+(d+r)) →L[ℝ] Space (b+r) :=
  terminalAppendCLM (A.comp (terminalExtensionOldProjection a d r)) (terminalExtensionNewProjection a d r)

@[simp] theorem terminalImplicitGraphProjection_append (A : Space (a+d) →L[ℝ] Space b)
    (x : Space a) (y : Space d) (z : Space r) :
    terminalImplicitGraphProjection A (Fin.append x (Fin.append y z)) = Fin.append (A (Fin.append x y)) z := by
  simp [terminalImplicitGraphProjection]

theorem terminalExtensionOldProjection_slice (x : Space a) (v : Space (d+r)) :
    terminalExtensionOldProjection a d r (Fin.append x v) = Fin.append x (firstBlockCLM d r v) := by
  simp [terminalExtensionOldProjection]

theorem terminalImplicitGraphProjection_slice (A : Space (a+d) →L[ℝ] Space b)
    (x : Space a) (v : Space (d+r)) :
    terminalImplicitGraphProjection A (Fin.append x v) =
      Fin.append (A (Fin.append x (firstBlockCLM d r v))) (lastBlockCLM d r v) := by
  simp [terminalImplicitGraphProjection,terminalExtensionOldProjection_slice,terminalExtensionNewProjection]

end Hilbert16.RawPackets
