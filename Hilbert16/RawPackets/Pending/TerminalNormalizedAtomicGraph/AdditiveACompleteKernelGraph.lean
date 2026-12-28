import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveALastEndpointTransferGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalLastTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CompleteKernelGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphValueJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointTransferData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ProjectedEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceCallGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The same original additive composition supplies a complete finite graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalModels
open scoped Topology

/-- The actual last expression or same-source call supplies a complete
finite graph for the original transfer and every old independent jet.
The old first and middle graphs determine its actual source arguments.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871. -/
theorem additiveA_complete_graph_from_last_transfer {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S)
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (sequence : ℕ → Space a)
    (last : AdditiveALastEndpointTransferGraphAt C Q A hA sequence) :
    ∃ pieces : Bool → AdditiveAEndpointPiece S,
      (∀ right, (pieces right).Realizes C A right sequence) ∧
      IsOpen (additiveACompositionDomain C Q A pieces) ∧
      (∀ᶠ n in atTop, sequence n ∈ additiveACompositionDomain C Q A pieces) ∧
      TerminalCompleteKernelGraph K (additiveACompositionDomain C Q A pieces) sequence := by
  obtain ⟨pieces, hpieces, hopen, htail, graph, hid, holdjets⟩ := last
  refine ⟨pieces, hpieces, hopen, htail, ?_⟩
  obtain ⟨r, calls, f, G, P, E₀, H₀, args, jet₀, hbase, hbranch, hamb, _, _, _, _,
    hvalue, hratio, hpos, hargreg, hsource, hargid, hjetreg, hjets, sources₀, regimes₀, callgraph⟩ := graph
  obtain ⟨T, E, H, jet, hTbase, hTbranch, hTamb, hE, hP, hHreg, hH, hreg, hout, hjet, sources, regimes, stategraph⟩ := callgraph
  obtain ⟨R, R_E, R_H, R_jet, hRbase, hRbranch, hRamb, hRE, hRP, hRHreg, hRH,
    hRout, hRreg, hRjets, Rsources, Rregimes, lastdata⟩ := stategraph
  obtain ⟨L, hLbase, hLbranch, hLeq, hLsub, hLE, hLP, hLHreg, hLH, Lsources, Lregimes,
    hFreg, hGreg, hFGid, hFjetreg, hGjetreg, hFjets, hGjets, hpiece⟩ := lastdata
  let U := additiveACompositionDomain C Q A pieces
  have hLU : L.base = U := hLbase.trans (hRbase.trans (hTbase.trans hbase))
  cases hp : pieces (!additiveAFirstEndpoint S) with
  | finite op =>
      rw [hp] at hpiece
      obtain ⟨hop, hvaluereg, hvalueid, hvaluejets⟩ := hpiece
      let e : TerminalExpression (fun j => terminalExtendCall 1 (terminalAppendedCallFamily P Q.call j)) :=
        .analytic _ op (additiveAProjectedEndpointFinite C _ (additiveALastOriginalEmbedding a r Q.call.argumentCount)
          A (!additiveAFirstEndpoint S) (terminalStateCoordinate _ (0 : Fin 1)))
      refine ⟨_, _, L, _, R_E, R_H, e, (fun word => terminalBranchJet R_H word e),
        hLU, hLE, hLP, hLHreg, ?_, hvaluereg, ?_, ?_, ?_, ?_, ?_, Lsources, Lregimes⟩
      · exact fun x hx => hLH x (by rwa [hLU])
      · intro x hx
        have h := hvalueid x (by rwa [hLU])
        have hv := congrArg (fun piece : AdditiveAEndpointPiece S =>
          piece.value C A (!additiveAFirstEndpoint S) (x, additiveAComposedMiddle C Q A pieces x)) hp
        exact h.trans (hv.symm.trans (hid x hx).2.2.2)
      · intro word x hx
        have h := hvaluejets word x (by rwa [hLU])
        have hj := congrArg (fun piece : AdditiveAEndpointPiece S =>
          independentJet word (fun y => piece.value C A (!additiveAFirstEndpoint S)
            (y, additiveAComposedMiddle C Q A pieces y)) x) hp
        exact h.trans (hj.symm.trans (holdjets word x hx))
      · exact fun x hx => L.regular x (by rwa [hLU])
      · exact fun x hx => L.unique x (by rwa [hLU])
      · filter_upwards [htail] with n hn
        exact L.tied _ (by rwa [hLU])
  | large center b B Qlast D op =>
      rw [hp] at hpiece
      obtain ⟨_, _, _, _, _, F, F_E, F_H, F_jet, hFbase, hFbranch, hFamb, hFE, hFP, hFHreg, hFH,
        hFreg, hFout, hFjet, Fsources, Fregimes⟩ := hpiece
      have hFU : F.base = U := hFbase.trans hLU
      refine ⟨_, _, F, _, F_E, F_H, terminalAppendedSourceValue _ Qlast.call, F_jet,
        hFU, hFE, hFP, hFHreg, ?_, hFreg, ?_, ?_, ?_, ?_, ?_, Fsources, Fregimes⟩
      · exact fun x hx => hFH x (by rwa [hLU])
      · intro x hx
        have h := hFout x (by rwa [hLU])
        have hv := congrArg (fun piece : AdditiveAEndpointPiece S =>
          piece.value C A (!additiveAFirstEndpoint S) (x, additiveAComposedMiddle C Q A pieces x)) hp
        exact h.trans (hv.symm.trans (hid x hx).2.2.2)
      · intro word x hx
        have h := hFjet word x (by rwa [hLU])
        have hj := congrArg (fun piece : AdditiveAEndpointPiece S =>
          independentJet word (fun y => piece.value C A (!additiveAFirstEndpoint S)
            (y, additiveAComposedMiddle C Q A pieces y)) x) hp
        exact h.trans (hj.symm.trans (holdjets word x hx))
      · exact fun x hx => F.regular x (by rwa [hFU])
      · exact fun x hx => F.unique x (by rwa [hFU])
      · filter_upwards [htail] with n hn
        exact F.tied _ (by rwa [hFU])

end Hilbert16.RawPackets
