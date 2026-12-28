import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointOrdinaryResidualArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphValueJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointArgumentData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointTransferData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ProjectedEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceCallGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableEventualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The actual last endpoint transfer on its admitted independent graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

/-- The finite operation stays on the same graph; a large endpoint
appends its actual residual arguments and the same selected source call.
Every old derivative uses the full branch chain rule. Old mixed guards
retain all-point argument identities, and the new stable room uses only
eventual equality of its actual arguments.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871. -/
theorem additiveA_last_endpoint_transfer {a d calls : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (A : ℝ) (right : Bool) (piece : AdditiveAEndpointPiece S)
    (G : RegularGraph a d) (P : Fin calls → PrimitiveCall (a + d))
    (E : Fin d → TerminalExpression P)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hP : ∀ z ∈ G.ambient, ∀ j, (P j).arguments z ∈ (P j).primitive.kernel.domain)
    (H : Fin a → Fin d → TerminalExpression P)
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ G.base, ∀ i j, (H i j).eval (Fin.append x (G.branch x)) = fderiv ℝ G.branch x (Pi.single i 1) j)
    (ι : Fin (a + (3 + 2)) ↪ Fin (a + d)) (v : TerminalExpression P) (value : Space a → ℝ)
    (sequence : ℕ → Space a)
    (data : LastEndpointArgumentData C A right piece G P H ι v value)
    (sources : ∀ j, PrimitiveLibraryChartCohortSources (P j).primitive.library)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (P j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n)))))
    (normalized : piece.normalized C A right sequence)
    (htail : ∀ᶠ n in atTop, sequence n ∈ G.base)
    (hinput : ∀ x ∈ G.base, value x = additiveAEndpointActionState C A right x 0) :
    LastEndpointTransferData C A right piece G P E H ι v value sequence := by
  obtain ⟨L, hbase, hbranch, heq, hsub, hf, hg, hargs, hfjreg, hgjreg, hfj, hgj, hpiece⟩ := data
  have hLE (z : Space (a + d)) (hz : z ∈ L.ambient) (j : Fin d) :
      (E j).RegularAt z ∧ (E j).eval z = L.equation z j := by
    rw [heq]
    exact hE z (hsub hz) j
  have hLP := fun z hz => hP z (hsub hz)
  have hLHreg := fun z hz => hHreg z (hsub hz)
  have hLH (x : Space a) (hx : x ∈ L.base) (i : Fin a) (j : Fin d) :
      (H i j).eval (Fin.append x (L.branch x)) = fderiv ℝ L.branch x (Pi.single i 1) j := by
    rw [hbranch]
    exact hH x (by rwa [← hbase]) i j
  have hLregimes : ∀ j, Nonempty (TerminalCallSequenceRegime (P j)
      (fun n => Fin.append (sequence n) (L.branch (sequence n)))) := by
    rw [hbranch]
    exact regimes
  refine ⟨L, hbase, hbranch, heq, hsub, hLE, hLP, hLHreg, hLH, sources, hLregimes,
    hf, hg, hargs, hfjreg, hgjreg, hfj, hgj, ?_⟩
  cases piece with
  | finite op =>
      refine ⟨hpiece, ?_⟩
      apply terminal_graph_value_jets L P H hLHreg hLH
        (.analytic _ op (additiveAProjectedEndpointFinite C P ι A right v))
        (fun z hz => ⟨hf z hz, hpiece z hz⟩)
      intro x hx
      change op.value (fun j => (additiveAProjectedEndpointFinite C P ι A right v j).eval _) = _
      rw [(hargs x (by rwa [← hbase])).1]
      rfl
  | large center b B Q D op =>
      obtain ⟨hr, hadmit, hid, hjreg, hj⟩ := hpiece
      obtain ⟨_, _, ⟨room⟩⟩ := normalized
      let args := additiveAProjectedEndpointResidual C P ι A right D op v
      have hevent : (fun n => additiveAEndpointOrdinaryResidualArguments C A right D op (sequence n)) =ᶠ[atTop]
          (fun n j => (args j).eval (Fin.append (sequence n) (L.branch (sequence n)))) := by
        filter_upwards [htail] with n hn
        rw [hid _ hn, hinput _ hn, additiveAEndpointResidualStateArguments_original]
      let newRoom := stableResidualRoomOfEventuallyEq Q _ _ hevent room
      refine ⟨hr, hadmit, hid, hjreg, hj, ?_⟩
      apply terminal_source_call_graph L P Q.call E hLE hLP H hLHreg hLH args hr
      · intro x hx
        exact hadmit _ (L.tied x hx).1
      · intro x hx
        change Q.room.kernel.transfer (fun j => (args j).eval (Fin.append x (L.branch x))) = _
        exact congrArg (fun z : Space Q.call.argumentCount => Q.room.kernel.transfer z) (hid x (by rwa [← hbase]))
      · exact sources
      · exact Q.sources
      · exact hLregimes
      · exact ⟨.large newRoom⟩

end Hilbert16.RawPackets
