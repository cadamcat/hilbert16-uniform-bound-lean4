import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateDerivatives
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OutputStateGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Appending an actual primitive output with its full independent jets -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

/-- The previous finite equations and full branch derivative expressions
supply a triangular output-state graph. No primitive is replaced by an
ordinary analytic operation; every old call and regime is embedded exactly.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
theorem terminal_output_state_graph {a d calls : ℕ} (G : RegularGraph a d)
    (P : Fin calls → PrimitiveCall (a + d)) (E : Fin d → TerminalExpression P)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hP : ∀ z ∈ G.ambient, ∀ j, (P j).arguments z ∈ (P j).primitive.kernel.domain)
    (H : Fin a → Fin d → TerminalExpression P)
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ G.base, ∀ i j, (H i j).eval (Fin.append x (G.branch x)) = fderiv ℝ G.branch x (Pi.single i 1) j)
    (e : TerminalExpression P) (he : ∀ z ∈ G.ambient, e.RegularAt z)
    (value : Space a → ℝ) (hvalue : ∀ x ∈ G.base, e.eval (Fin.append x (G.branch x)) = value x)
    (sequence : ℕ → Space a)
    (sources : ∀ j, PrimitiveLibraryChartCohortSources (P j).primitive.library)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (P j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n))))) :
    TerminalOutputStateGraph G P e value sequence := by
  let F := fun _ : Fin 1 => e
  have hF : ∀ z ∈ G.ambient, ∀ j, (F j).RegularAt z := fun z hz _ => he z hz
  let T := terminalExpressionGraphExtension G F hF
  let P' := fun j => terminalExtendCall 1 (P j)
  let H' := terminalStateBranchPartials H F
  let output : TerminalExpression P' := terminalStateCoordinate P' (0 : Fin 1)
  let jet := fun word => terminalBranchJet H' word output
  have hbranch (x : Space a) : T.branch x = Fin.append (G.branch x)
      (fun _ : Fin 1 => e.eval (Fin.append x (G.branch x))) := rfl
  have hproject (x : Space a) : terminalExtensionOldProjection a d 1 (Fin.append x (T.branch x)) =
      Fin.append x (G.branch x) := by rw [hbranch, terminalExtensionOldProjection_append]
  have hTreg (z : Space (a + (d + 1))) (hz : z ∈ T.ambient) : ∀ i j, (H' i j).RegularAt z :=
    terminalStateBranchPartials_regular H F z (hHreg _ hz) (hF _ hz)
  have hTderiv (x : Space a) (hx : x ∈ T.base) (i : Fin a) (j : Fin (d + 1)) :
      (H' i j).eval (Fin.append x (T.branch x)) = fderiv ℝ T.branch x (Pi.single i 1) j :=
    terminalStateBranchPartials_derivative G H hH F hF hx i j
  have hout (x : Space a) (hx : x ∈ G.base) : output.eval (Fin.append x (T.branch x)) = value x := by
    rw [terminalStateCoordinate_eval, hbranch, terminalExtensionNewProjection_append]
    exact hvalue x hx
  refine ⟨T, terminalStateEquationExpressions E F, H', jet, rfl, hbranch, (fun _ hz => hz),
    terminalStateEquationExpressions_finite G E hE F hF, ?_, hTreg, hTderiv, ?_, ?_, ?_, sources, ?_⟩
  · intro z hz j
    rw [terminalExtendCall_arguments]
    exact hP _ hz j
  · intro x hx
    rw [hbranch, terminal_lastBlock_append]
    exact hvalue x hx
  · intro z hz
    exact ⟨(terminalExtendExpression_regular _ _ _).mpr (he _ hz),
      fun word => terminalBranchJet_regular H' word output z (hTreg z hz) trivial⟩
  · intro word x hx
    have hj := terminalBranchJet_eval T.branch H' word output T.base T.base_open T.branch_analytic
      (fun y hy => hTreg _ (T.tied y hy).1) hTderiv (fun _ _ => trivial) x hx
    refine hj.trans (Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq word _ _ x ?_)
    exact Eventually.mono (G.base_open.mem_nhds hx) fun y hy => hout y hy
  · intro j
    obtain ⟨room⟩ := regimes j
    exact ⟨terminalExtendedCallRegime 1 (P j) _ _ (fun n => hproject (sequence n)) room⟩

end Hilbert16.RawPackets
