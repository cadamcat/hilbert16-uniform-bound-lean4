import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdmittedSourceBase
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedFirstValueGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedOrdinaryExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraph
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # One actual undamped source call on a finite independent graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}
  (U : MixedUndampedPreparedSource C V limit r rates)

def mixedUndampedSourceAdmittedGraph (swapped : Bool) (L : BoundedAnalyticOperation a) :=
  terminalAdmittedSourceGraph (mixedUndampedFirstValueGraph C U L) U.middleCall
    (mixedUndampedAnchorExpressions C U.cut swapped L)
    (fun _ hz => mixedUndampedFirstValueGraph_anchor_regular C U swapped L hz)

theorem mixedUndampedSourceAdmittedGraph_base (swapped : Bool) (L : BoundedAnalyticOperation a)
    (x : Space a) : x ∈ (mixedUndampedSourceAdmittedGraph C U swapped L).base ↔
      x ∈ mixedUndampedSourceDomain C U L := by
  constructor
  · intro hx
    refine ⟨hx.1,?_⟩
    have hn := hx.2
    change U.middleCall.arguments (fun j => (mixedUndampedAnchorExpressions C U.cut swapped L j).eval
      (terminalGraphLift (mixedReciprocalRatios C) x)) ∈ U.middleCall.primitive.kernel.domain at hn
    rw [mixedUndampedAnchorExpressions_eval C U swapped L hx.1.1.1,
      mixedUndampedCompositeAnchor_arguments C U] at hn
    exact hn
  · intro hx
    refine ⟨hx.1,?_⟩
    change U.middleCall.arguments (fun j => (mixedUndampedAnchorExpressions C U.cut swapped L j).eval
      (terminalGraphLift (mixedReciprocalRatios C) x)) ∈ U.middleCall.primitive.kernel.domain
    rw [mixedUndampedAnchorExpressions_eval C U swapped L hx.1.1.1,
      mixedUndampedCompositeAnchor_arguments C U]
    exact hx.2

theorem mixedUndampedSourceAdmittedGraph_anchor_regular (swapped : Bool) (L : BoundedAnalyticOperation a)
    {z : Space (a+2)} (hz : z ∈ (mixedUndampedSourceAdmittedGraph C U swapped L).ambient) :
    ∀ j, (mixedUndampedAnchorExpressions C U.cut swapped L j).RegularAt z := by
  change z ∈ (mixedUndampedFirstValueGraph C U L).ambient at hz
  exact mixedUndampedFirstValueGraph_anchor_regular C U swapped L hz

theorem mixedUndampedSourceAdmittedGraph_admitted (swapped : Bool) (L : BoundedAnalyticOperation a)
    {x : Space a} (hx : x ∈ (mixedUndampedSourceAdmittedGraph C U swapped L).base) :
    U.middleCall.arguments (fun j => (mixedUndampedAnchorExpressions C U.cut swapped L j).eval
      (Fin.append x ((mixedUndampedSourceAdmittedGraph C U swapped L).branch x))) ∈
        U.middleCall.primitive.kernel.domain := by
  exact terminalAdmittedSourceGraph_admitted _ _ _ _ hx

/-- Append the whole actual old, auxiliary and middle tuple. The
independent source domain is retained throughout the enlarged ambient.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
def mixedUndampedSourceGraph (swapped : Bool) (L : BoundedAnalyticOperation a) :
    RegularGraph a (MixedUndampedGraphExtra a S) :=
  terminalSourceArgumentGraph (mixedUndampedSourceAdmittedGraph C U swapped L) U.middleCall
    (mixedUndampedAnchorExpressions C U.cut swapped L)
    (fun _ hz => mixedUndampedSourceAdmittedGraph_anchor_regular C U swapped L hz)
    (fun _ hx => mixedUndampedSourceAdmittedGraph_admitted C U swapped L hx)

abbrev mixedUndampedSourceCalls :=
  terminalAppendedCallFamily (Fin.elim0 : Fin 0 → PrimitiveCall (a+2)) U.middleCall

def mixedUndampedSourceEquations (swapped : Bool) (L : BoundedAnalyticOperation a) :=
  terminalSourceArgumentEquations U.middleCall (mixedUndampedAnchorExpressions C U.cut swapped L)
    (mixedReciprocalRatioEquations C)

theorem mixedUndampedSourceEquations_finite (swapped : Bool) (L : BoundedAnalyticOperation a)
    {z : Space (a+MixedUndampedGraphExtra a S)} (hz : z ∈ (mixedUndampedSourceGraph C U swapped L).ambient) :
    ∀ j, (mixedUndampedSourceEquations C U swapped L j).RegularAt z ∧
      (mixedUndampedSourceEquations C U swapped L j).eval z =
        (mixedUndampedSourceGraph C U swapped L).equation z j :=
  terminalSourceArgumentEquations_finite (mixedUndampedSourceAdmittedGraph C U swapped L) U.middleCall
    (mixedUndampedAnchorExpressions C U.cut swapped L) _ _ (mixedReciprocalRatioEquations C)
    (fun _ hy => mixedUndampedFirstValueGraph_equations C U L hy) z hz

theorem mixedUndampedSourceCalls_admitted (swapped : Bool) (L : BoundedAnalyticOperation a)
    {z : Space (a+MixedUndampedGraphExtra a S)} (hz : z ∈ (mixedUndampedSourceGraph C U swapped L).ambient) :
    ∀ j, (mixedUndampedSourceCalls C U j).arguments z ∈ (mixedUndampedSourceCalls C U j).primitive.kernel.domain :=
  terminalSourceArgumentGraph_calls_admitted (mixedUndampedSourceAdmittedGraph C U swapped L) U.middleCall
    (mixedUndampedAnchorExpressions C U.cut swapped L) _ _ (fun _ _ j => j.elim0) z hz

theorem mixedUndampedSourceGraph_base (swapped : Bool) (L : BoundedAnalyticOperation a) (x : Space a) :
    x ∈ (mixedUndampedSourceGraph C U swapped L).base ↔ x ∈ mixedUndampedSourceDomain C U L :=
  mixedUndampedSourceAdmittedGraph_base C U swapped L x

theorem mixedUndampedSourceGraph_branch (swapped : Bool) (L : BoundedAnalyticOperation a)
    {x : Space a} (hx : x ∈ mixedUndampedSourceDomain C U L) :
    (mixedUndampedSourceGraph C U swapped L).branch x =
      Fin.append ((mixedReciprocalRatioGraph C).branch x) (mixedUndampedCompositeAnchor C U swapped L x) := by
  rw [mixedUndampedSourceGraph,terminalSourceArgumentGraph_branch]
  exact congrArg (Fin.append ((mixedReciprocalRatioGraph C).branch x))
    (mixedUndampedAnchorExpressions_eval C U swapped L hx.1.1.1)

theorem mixedUndampedSourceGraph_ratio (swapped : Bool) (L : BoundedAnalyticOperation a) (x : Space a) :
    (fun j => (Fin.append x ((mixedUndampedSourceGraph C U swapped L).branch x))
      (terminalExtensionOldEmbedding a 2 (MixedUndampedAnchorArity a S) j)) =
        terminalGraphLift (mixedReciprocalRatios C) x := by
  rw [terminalExtensionOldEmbedding_projection,mixedUndampedSourceGraph,
    terminalSourceArgumentGraph_branch,terminalExtensionOldProjection_append]
  rfl

theorem mixedUndampedSourceGraph_anchor (swapped : Bool) (L : BoundedAnalyticOperation a)
    {x : Space a} (hx : x ∈ mixedUndampedSourceDomain C U L) :
    terminalExtensionNewProjection a 2 (MixedUndampedAnchorArity a S)
      (Fin.append x ((mixedUndampedSourceGraph C U swapped L).branch x)) =
        mixedUndampedCompositeAnchor C U swapped L x := by
  rw [mixedUndampedSourceGraph_branch C U swapped L hx,terminalExtensionNewProjection_append]

end Hilbert16.RawPackets
