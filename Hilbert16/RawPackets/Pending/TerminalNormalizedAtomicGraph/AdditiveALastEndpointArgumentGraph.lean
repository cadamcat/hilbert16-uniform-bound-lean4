import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveALastEndpointArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleStateGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointArgumentData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OutputStateGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceOutputStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Producing last arguments from the actual middle output state -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
  (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))

/-- The produced middle state supplies the actual last input coordinate.
Transported old coefficients and independent state arguments give the
last finite or residual source domain, retaining every old graph link.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871. -/
theorem additiveA_last_arguments_from_middle_state (A : ℝ) (hA : 1 < A)
    (U : Set (Space a)) (value output : Space a → ℝ) (piece : AdditiveAEndpointPiece S)
    (sequence : ℕ → Space a) (state : AdditiveAMiddleStateGraph C Q A hA U value output sequence)
    (hcut : U ⊆ additiveAMiddleCutDomain C A)
    (hdom : ∀ x ∈ U, (x, output x) ∈ piece.domain C A (!additiveAFirstEndpoint S)) :
    AdditiveALastEndpointArgumentGraph C Q A hA U value output piece sequence := by
  obtain ⟨r, calls, f, G, P, E, H, args, jet, hbase, hbranch, hamb, hE, hP, hHreg, hH,
    hstate, hratio, hpositive, hargreg, hargdomain, hargs, hjetreg, hjets, sources, regimes, sourcegraph⟩ := state
  obtain ⟨T, T_E, T_H, T_jet, hTbase, hTbranch, hTamb, hTE, hTP, hTHreg, hTH,
    hTreg, hTout, hTjets, Tsources, Tregimes, stategraph⟩ := sourcegraph
  obtain ⟨R, R_E, R_H, R_jet, hRbase, hRbranch, hRamb, hRE, hRP, hRHreg, hRH,
    hRout, hRreg, hRjets, Rsources, Rregimes⟩ := stategraph
  let t := ((((3 + 2) + r) + 1) + 1)
  let d := t + Q.call.argumentCount
  let P' := fun j => terminalExtendCall 1 (terminalAppendedCallFamily P Q.call j)
  let ι := additiveALastOriginalEmbedding a r Q.call.argumentCount
  let v : TerminalExpression P' := terminalStateCoordinate P' (0 : Fin 1)
  have hRproject (x : Space a) : terminalExtensionOldProjection a d 1 (Fin.append x (R.branch x)) =
      Fin.append x (T.branch x) :=
    (congrArg (fun w : Space (d + 1) => terminalExtensionOldProjection a d 1 (Fin.append x w)) (hRbranch x)).trans
      (terminalExtensionOldProjection_append x (T.branch x) _)
  have hTproject (x : Space a) : terminalExtensionOldProjection a t Q.call.argumentCount (Fin.append x (T.branch x)) =
      Fin.append x (G.branch x) :=
    (congrArg (fun w : Space (t + Q.call.argumentCount) =>
      terminalExtensionOldProjection a t Q.call.argumentCount (Fin.append x w)) (hTbranch x)).trans
        (terminalExtensionOldProjection_append x (G.branch x)
          (fun j : Fin Q.call.argumentCount => (args j).eval (Fin.append x (G.branch x))))
  have hproj (x : Space a) : (fun j => (Fin.append x (R.branch x)) (ι j)) =
      Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x) := by
    refine (additiveALastOriginalEmbedding_projection _).trans ?_
    refine (congrArg (additiveAMiddleOriginalProjection (a := a) r)
      ((congrArg (terminalExtensionOldProjection a t Q.call.argumentCount) (hRproject x)).trans (hTproject x))).trans ?_
    exact additiveAMiddleOriginalProjection_branch C A hA G f hbranch x
  have hbaseR : R.base = U := hRbase.trans (hTbase.trans hbase)
  refine ⟨r, calls, f, G, P, E, H, args, jet, hbase, hbranch, hamb, hE, hP, hHreg, hH,
    hstate, hratio, hpositive, hargreg, hargdomain, hargs, hjetreg, hjets, sources, regimes,
    T, T_E, T_H, T_jet, hTbase, hTbranch, hTamb, hTE, hTP, hTHreg, hTH, hTreg, hTout, hTjets,
    Tsources, Tregimes, R, R_E, R_H, R_jet, hRbase, hRbranch, hRamb, hRE, hRP, hRHreg, hRH,
    hRout, hRreg, hRjets, Rsources, Rregimes, ?_⟩
  apply additiveA_last_endpoint_arguments C A hA (!additiveAFirstEndpoint S) piece R P' R_H hRHreg
    (fun x hx => hRH x (by rwa [← hRbase])) ι
  · intro z hz
    have hold := (hamb _ (hTamb _ (hRamb z hz)).1).1
    exact (additiveALastOriginalEmbedding_projection z).symm ▸ hold
  · exact hproj
  · exact fun x hx => hcut (by rwa [← hbaseR])
  · exact fun _ _ => trivial
  · intro x hx
    rw [terminalStateCoordinate_eval]
    simpa only [terminalExtensionNewProjection, ContinuousLinearMap.comp_apply, terminal_lastBlock_append]
      using hRout x (by rwa [← hRbase])
  · exact fun x hx => hdom x (by rwa [← hbaseR])

end Hilbert16.RawPackets
