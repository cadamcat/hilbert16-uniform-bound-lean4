import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeExtensionDerivatives
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateDerivatives
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Constructing the next actual transfer state on a finite graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

/-- Append the actual transfer output as a new state, using the retained
original branch and appended-argument links to construct its full chain
rule. Equations, primitive domains, source libraries and independent call
regimes survive on one regular graph.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
theorem terminal_transfer_state_graph {a old : ℕ} (original : RegularGraph a old)
    (H₀ : Fin a → Fin old → CallFreeTerminalExpression (a + old))
    (hHreg : ∀ z ∈ original.ambient, ∀ i j, (H₀ i j).RegularAt z)
    (hH : ∀ x ∈ original.base, ∀ i j, (H₀ i j).eval (Fin.append x (original.branch x)) =
      fderiv ℝ original.branch x (Pi.single i 1) j)
    (U : Set (Space a)) (hsub : U ⊆ original.base) (value : Space a → ℝ)
    (sequence : ℕ → Space a) (input : TerminalLocalTransferGraph original U value sequence) :
    TerminalTransferStateGraph original U value sequence := by
  obtain ⟨r, calls, f, G, P, E, e, oldjet, hbase, hbranch, hamb, hE, hP, hreg, hid, hjets, sources, regimes⟩ := input
  let Hfree := terminalCallFreeExtensionPartials H₀ f
  let H := fun i j => liftCallFreeTerminal P (Function.Embedding.refl _) (Hfree i j)
  have hHfree (z : Space (a + (old + r))) (hz : z ∈ G.ambient) : ∀ i j, (Hfree i j).RegularAt z :=
    terminalCallFreeExtensionPartials_regular H₀ f z (hHreg _ (hamb z hz).1) (hamb z hz).2
  have hHfull (z : Space (a + (old + r))) (hz : z ∈ G.ambient) : ∀ i j, (H i j).RegularAt z :=
    fun i j => (liftCallFreeTerminal_regular _ _ _ _).mpr (hHfree z hz i j)
  have hHderiv (x : Space a) (hx : x ∈ G.base) (i : Fin a) (j : Fin (old + r)) :
      (H i j).eval (Fin.append x (G.branch x)) = fderiv ℝ G.branch x (Pi.single i 1) j := by
    have hxo : x ∈ original.base := hsub (by rwa [← hbase])
    rw [liftCallFreeTerminal_eval]
    exact terminalCallFreeExtensionPartials_derivative original G H₀ f hbranch hx hxo
      (by
        have h := (hamb _ (G.tied x hx).1).2
        rw [hbranch, terminalExtensionOldProjection_append] at h
        exact h) (hH x hxo) i j
  let F := fun _ : Fin 1 => e
  have hF : ∀ z ∈ G.ambient, ∀ j, (F j).RegularAt z := fun z hz _ => (hreg z hz).1
  let T := terminalExpressionGraphExtension G F hF
  let P' := fun j => terminalExtendCall 1 (P j)
  let H' := terminalStateBranchPartials H F
  let output : TerminalExpression P' := terminalStateCoordinate P' (0 : Fin 1)
  let jet := fun word => terminalBranchJet H' word output
  have hTbase : T.base = U := hbase
  have hTbranch (x : Space a) : T.branch x = Fin.append (G.branch x)
      (fun _ : Fin 1 => e.eval (Fin.append x (G.branch x))) := rfl
  have hproject (x : Space a) : terminalExtensionOldProjection a (old + r) 1 (Fin.append x (T.branch x)) =
      Fin.append x (G.branch x) := by rw [hTbranch, terminalExtensionOldProjection_append]
  have hTreg (z : Space (a + ((old + r) + 1))) (hz : z ∈ T.ambient) : ∀ i j, (H' i j).RegularAt z :=
    terminalStateBranchPartials_regular H F z (hHfull _ hz) (hF _ hz)
  have hTderiv (x : Space a) (hx : x ∈ T.base) (i : Fin a) (j : Fin ((old + r) + 1)) :
      (H' i j).eval (Fin.append x (T.branch x)) = fderiv ℝ T.branch x (Pi.single i 1) j :=
    terminalStateBranchPartials_derivative G H hHderiv F hF hx i j
  have hout (x : Space a) (hx : x ∈ U) : output.eval (Fin.append x (T.branch x)) = value x := by
    rw [terminalStateCoordinate_eval, hTbranch, terminalExtensionNewProjection_append]
    exact hid x hx
  refine ⟨r, calls, f, T, P', terminalStateEquationExpressions E F, H', jet, hTbase, ?_, ?_, ?_, ?_, hTreg, ?_, ?_, ?_, ?_, sources, ?_⟩
  · intro x
    rw [hTbranch, terminal_firstBlock_append]
    exact hbranch x
  · intro z hz
    exact hamb _ hz
  · exact terminalStateEquationExpressions_finite G E hE F hF
  · intro z hz j
    rw [terminalExtendCall_arguments]
    exact hP _ hz j
  · intro x hx
    exact hTderiv x (by rwa [hTbase])
  · intro x hx
    rw [hTbranch, terminal_lastBlock_append]
    exact hid x hx
  · intro z hz word
    exact terminalBranchJet_regular H' word output z (hTreg z hz) trivial
  · intro word x hx
    have h := terminalBranchJet_eval T.branch H' word output T.base T.base_open T.branch_analytic
      (fun y hy => hTreg _ (T.tied y hy).1) hTderiv (fun _ _ => trivial) x (by rwa [hTbase])
    refine h.trans (Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq word _ _ x ?_)
    exact Eventually.mono ((hTbase ▸ T.base_open).mem_nhds hx) fun y hy => hout y hy
  · intro j
    obtain ⟨regime⟩ := regimes j
    exact ⟨terminalExtendedCallRegime 1 (P j) _ _ (fun n => hproject (sequence n)) regime⟩

end Hilbert16.RawPackets
