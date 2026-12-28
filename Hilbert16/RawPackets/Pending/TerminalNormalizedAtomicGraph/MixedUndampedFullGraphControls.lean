import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedFullValueGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedOrdinaryExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraphRegimes
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Sources, chambers and the actual divergent clock on the full mixed graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}
  (U : MixedUndampedPreparedSource C V limit r rates)

theorem mixedUndampedSourceCalls_sources :
    ∀ j, PrimitiveLibraryChartCohortSources (mixedUndampedSourceCalls C U j).primitive.library :=
  terminalSourceArgumentGraph_sources (Fin.elim0 : Fin 0 → PrimitiveCall (a+2)) U.middleCall
    (fun j => j.elim0) U.source.primitive_sources

theorem mixedUndampedFullValueGraph_anchor (swapped : Bool) (F : Bool → MixedFiniteFlowOperation C)
    (whole : U.WholeMiddle) {x : Space a}
    (hx : x ∈ mixedUndampedCompositeDomain C U (fun left => (F left).operation)) :
    terminalExtensionNewProjection a 2 (MixedUndampedAnchorArity a S)
      (Fin.append x ((mixedUndampedFullValueGraph C U swapped (fun left => (F left).operation)).branch x)) =
        mixedUndampedMiddleAnchor C U.cut swapped x := by
  change terminalExtensionNewProjection a 2 (MixedUndampedAnchorArity a S)
    (Fin.append x ((mixedUndampedSourceGraph C U swapped (F true).operation).branch x)) = _
  rw [mixedUndampedSourceGraph_anchor C U swapped (F true).operation hx.1]
  unfold mixedUndampedCompositeAnchor mixedUndampedMiddleAnchor
  rw [(mixed_undamped_composition_domain_original C U F whole hx).1]

/-- The entire independent middle-call tuple survives unchanged,
including its actual auxiliary coordinate and SAME source library.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:838–871. -/
theorem mixedUndampedFullValueGraph_regimes (swapped : Bool) (F : Bool → MixedFiniteFlowOperation C)
    (whole : U.WholeMiddle) (point : ℕ → Space a)
    (hbase : ∀ n, point n ∈ mixedUndampedCompositeDomain C U (fun left => (F left).operation))
    (room : LargeTerminalCallRoom U.middleCall
      (fun n => mixedUndampedMiddleAnchor C U.cut swapped (point n))) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (mixedUndampedSourceCalls C U j)
      (fun n => Fin.append (point n)
        ((mixedUndampedFullValueGraph C U swapped (fun left => (F left).operation)).branch (point n)))) := by
  change ∀ j, Nonempty (TerminalCallSequenceRegime (mixedUndampedSourceCalls C U j)
    (fun n => Fin.append (point n) ((mixedUndampedSourceGraph C U swapped (F true).operation).branch (point n))))
  apply terminalSourceArgumentGraph_regimes (mixedUndampedSourceAdmittedGraph C U swapped (F true).operation)
    (Fin.elim0 : Fin 0 → PrimitiveCall (a+2)) U.middleCall
    (mixedUndampedAnchorExpressions C U.cut swapped (F true).operation) _ _ point (fun j => j.elim0)
  have heq : (fun n j => (mixedUndampedAnchorExpressions C U.cut swapped (F true).operation j).eval
      (Fin.append (point n) ((mixedUndampedSourceAdmittedGraph C U swapped (F true).operation).branch (point n)))) =
      (fun n => mixedUndampedMiddleAnchor C U.cut swapped (point n)) := by
    funext n
    change (fun j => (mixedUndampedAnchorExpressions C U.cut swapped (F true).operation j).eval
      (terminalGraphLift (mixedReciprocalRatios C) (point n))) = _
    rw [mixedUndampedAnchorExpressions_eval C U swapped (F true).operation (hbase n).1.1.1.1]
    unfold mixedUndampedCompositeAnchor mixedUndampedMiddleAnchor
    rw [(mixed_undamped_composition_domain_original C U F whole (hbase n)).1]
  rw [heq]
  exact ⟨.large room⟩

def mixedUndampedMiddleClockCoordinate : Fin (a+MixedUndampedGraphExtra a S) :=
  terminalExtensionNewEmbedding a 2 (MixedUndampedAnchorArity a S)
    ((0 : Fin (MixedOriginalArity S)).natAdd (a+1))

/-- The divergent source length is a literal added coordinate, rather
than an unbounded linear combination of old coordinates.
Source: 10-terminal.tex:890–945; 11-counting.tex:838–871. -/
theorem mixedUndampedFullValueGraph_clock (swapped : Bool) (F : Bool → MixedFiniteFlowOperation C)
    (whole : U.WholeMiddle) {x : Space a}
    (hx : x ∈ mixedUndampedCompositeDomain C U (fun left => (F left).operation)) :
    (Fin.append x ((mixedUndampedFullValueGraph C U swapped (fun left => (F left).operation)).branch x))
      (mixedUndampedMiddleClockCoordinate (a := a) (S := S)) =
        mixedReciprocalMiddleLength U.cut (C.layout x).1 (C.layout x).2.1 := by
  have h := congrFun (mixedUndampedFullValueGraph_anchor C U swapped F whole hx)
    ((0 : Fin (MixedOriginalArity S)).natAdd (a+1))
  have hproj := congrFun (terminalExtensionNewEmbedding_projection
    (Fin.append x ((mixedUndampedFullValueGraph C U swapped (fun left => (F left).operation)).branch x)))
    ((0 : Fin (MixedOriginalArity S)).natAdd (a+1))
  rw [show (Fin.append x ((mixedUndampedFullValueGraph C U swapped (fun left => (F left).operation)).branch x))
      (mixedUndampedMiddleClockCoordinate (a := a) (S := S)) = _ from hproj.trans h]
  simp [mixedUndampedMiddleAnchor,mixedUndampedMiddleArguments,mixedEquiv,mixedEquivLin]
  rfl

end Hilbert16.RawPackets
