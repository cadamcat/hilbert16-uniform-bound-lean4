import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraphRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceCallGraphDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Constructing a source-backed call and its full implicit jet graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

/-- Append the actual arguments, impose the new independent source domain,
and transport every old equation and derivative to the combined call
family. Repeated full graph differentiation gives every old output jet.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871. -/
theorem terminal_source_call_graph {a d b calls : ℕ} (G : RegularGraph a d)
    (P : Fin calls → PrimitiveCall (a + d)) (source : PrimitiveCall b)
    (E : Fin d → TerminalExpression P)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hP : ∀ z ∈ G.ambient, ∀ j, (P j).arguments z ∈ (P j).primitive.kernel.domain)
    (H : Fin a → Fin d → TerminalExpression P)
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ G.base, ∀ i j, (H i j).eval (Fin.append x (G.branch x)) = fderiv ℝ G.branch x (Pi.single i 1) j)
    (args : Fin b → TerminalExpression P) (hreg : ∀ z ∈ G.ambient, ∀ j, (args j).RegularAt z)
    (hadmit : ∀ x ∈ G.base, source.arguments (fun j => (args j).eval (Fin.append x (G.branch x))) ∈
      source.primitive.kernel.domain)
    (value : Space a → ℝ)
    (hvalue : ∀ x ∈ G.base, source.primitive.kernel.transfer
      (source.arguments (fun j => (args j).eval (Fin.append x (G.branch x)))) = value x)
    (sequence : ℕ → Space a)
    (sources : ∀ j, PrimitiveLibraryChartCohortSources (P j).primitive.library)
    (newSource : PrimitiveLibraryChartCohortSources source.primitive.library)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (P j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n)))))
    (newRegime : Nonempty (TerminalCallSequenceRegime source
      (fun n j => (args j).eval (Fin.append (sequence n) (G.branch (sequence n)))))) :
    TerminalSourceCallGraph G P source args value sequence := by
  let T := terminalSourceArgumentGraph G source args hreg hadmit
  let H' := terminalSourceArgumentPartials source args H
  let e := terminalAppendedSourceValue P source
  let jet := fun word => terminalBranchJet H' word e
  have hTreg (z : Space (a + (d + b))) (hz : z ∈ T.ambient) : ∀ i j, (H' i j).RegularAt z :=
    terminalSourceArgumentPartials_regular G source args hreg hadmit H hHreg z hz
  have hTderiv (x : Space a) (hx : x ∈ T.base) (i : Fin a) (j : Fin (d + b)) :
      (H' i j).eval (Fin.append x (T.branch x)) = fderiv ℝ T.branch x (Pi.single i 1) j :=
    terminalSourceArgumentPartials_derivative G source args hreg hadmit H hH hx i j
  have hereg (z : Space (a + (d + b))) (hz : z ∈ T.ambient) : e.RegularAt z :=
    (terminalAppendedSourceValue_regular P source z).mpr hz.2
  have heval (x : Space a) (hx : x ∈ T.base) : e.eval (Fin.append x (T.branch x)) = value x := by
    rw [terminalAppendedSourceValue_eval, terminalSourceArgumentGraph_branch,
      terminalExtensionNewProjection_append]
    exact hvalue x hx
  refine ⟨T, terminalSourceArgumentEquations source args E, H', jet, rfl,
    terminalSourceArgumentGraph_branch G source args hreg hadmit,
    (fun _ hz => terminalSourceArgumentGraph_ambient G source args hreg hadmit hz),
    terminalSourceArgumentEquations_finite G source args hreg hadmit E hE,
    terminalSourceArgumentGraph_calls_admitted G source args hreg hadmit hP,
    hTreg, hTderiv, ?_, heval, ?_, terminalSourceArgumentGraph_sources P source sources newSource,
    terminalSourceArgumentGraph_regimes G P source args hreg hadmit sequence regimes newRegime⟩
  · intro z hz
    exact ⟨hereg z hz, fun word => terminalBranchJet_regular H' word e z (hTreg z hz) (hereg z hz)⟩
  · intro word x hx
    have hj := terminalBranchJet_eval T.branch H' word e T.base T.base_open T.branch_analytic
      (fun y hy => hTreg _ (T.tied y hy).1) hTderiv (fun y hy => hereg _ (T.tied y hy).1) x hx
    refine hj.trans (Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq word _ _ x ?_)
    exact Eventually.mono (T.base_open.mem_nhds hx) fun y hy => heval y hy

end Hilbert16.RawPackets
