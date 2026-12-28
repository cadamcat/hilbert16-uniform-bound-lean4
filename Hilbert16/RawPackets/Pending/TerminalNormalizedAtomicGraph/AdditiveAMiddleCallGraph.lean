import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRoomTransport
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceCallGraphDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Adding the same middle source call to its actual argument graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
  (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))

/-- The actual middle arguments are appended as independent coordinates.
The SAME source call uses them directly, while its existing ordinary ball
and affine chamber survive the eventual physical argument identity.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871. -/
theorem additiveA_middle_call_graph_from_arguments (A : ℝ) (hA : 1 < A)
    (U : Set (Space a)) (value : Space a → ℝ) (sequence : ℕ → Space a)
    (graph : AdditiveAMiddleArgumentGraph C Q A hA U value sequence)
    (htail : ∀ᶠ n in atTop, sequence n ∈ U)
    (hvalue : ∀ x ∈ U, value x = additiveAMiddleInput C A x)
    (newSource : PrimitiveLibraryChartCohortSources Q.primitive.library)
    (room : LargeTerminalCallRoom Q.call
      (fun n => additiveAMiddleArguments C Q A (sequence n) (additiveAMiddleInput C A (sequence n)))) :
    AdditiveAMiddleCallGraph C Q A hA U value
      (fun x => Q.room.kernel.transfer (additiveAMiddleArguments C Q A x (value x))) sequence := by
  obtain ⟨r, calls, f, G, P, E, H, args, jet, hbase, hbranch, hamb, hE, hP, hHreg, hH,
    hstate, hratio, hpositive, hargreg, hargdomain, hargs, hjetreg, hjets, sources, regimes⟩ := graph
  have heq : (fun n => additiveAMiddleArguments C Q A (sequence n) (additiveAMiddleInput C A (sequence n))) =ᶠ[atTop]
      (fun n j => (args j).eval (Fin.append (sequence n) (G.branch (sequence n)))) := by
    filter_upwards [htail] with n hn
    exact ((hargs _ hn).trans (congrArg (additiveAMiddleArguments C Q A (sequence n)) (hvalue _ hn))).symm
  let newRoom := additiveAMiddleRoomOfEventuallyEq Q _ _ heq room
  refine ⟨r, calls, f, G, P, E, H, args, jet, hbase, hbranch, hamb, hE, hP, hHreg, hH,
    hstate, hratio, hpositive, hargreg, hargdomain, hargs, hjetreg, hjets, sources, regimes, ?_⟩
  apply terminal_source_call_graph G P Q.call E hE hP H hHreg
    (fun x hx => hH x (by rwa [← hbase])) args hargreg
  · intro x hx
    exact hargdomain _ (G.tied x hx).1
  · intro x hx
    change Q.room.kernel.transfer (fun j => (args j).eval (Fin.append x (G.branch x))) = _
    exact congrArg (fun z : Space Q.call.argumentCount => Q.room.kernel.transfer z) (hargs x (by rwa [← hbase]))
  · exact sources
  · exact newSource
  · exact regimes
  · exact ⟨.large newRoom⟩

end Hilbert16.RawPackets
