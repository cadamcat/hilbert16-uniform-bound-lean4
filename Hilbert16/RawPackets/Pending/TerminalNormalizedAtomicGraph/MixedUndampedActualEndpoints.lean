import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallRegimeSubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointOperations
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Actual ordinary endpoints retain the same independent undamped middle room -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}

def MixedUndampedPreparedSource.FiniteEndpointOperations
    (U : MixedUndampedPreparedSource C V limit r rates) : Prop :=
  ∃ Q : MixedAuxiliaryRegimeSelection C (sequence ∘ V.subsequence),
    ∃ room : LargeTerminalCallRoom U.middleCall
      (fun n => mixedUndampedMiddleAnchor C U.cut Q.swapped (sequence (V.subsequence (Q.subsequence n)))),
    ∃ F : Bool → MixedFiniteFlowOperation C,
      (∀ left, Tendsto (fun n => mixedUndampedEndpointArguments C U.cut left
        (sequence (V.subsequence (Q.subsequence n)))) atTop (𝓝 (F left).operation.center)) ∧
      ∀ n,
        mixedReciprocalCut U.cut (C.layout (sequence (V.subsequence (Q.subsequence n)))).1
          (C.layout (sequence (V.subsequence (Q.subsequence n)))).2.1 < 1/2 ∧
        mixedUndampedMiddleArguments (S := S) C U.cut
          (sequence (V.subsequence (Q.subsequence n))) ∈ U.source.room.kernel.domain ∧
        ∀ left, mixedUndampedEndpointArguments C U.cut left
          (sequence (V.subsequence (Q.subsequence n))) ∈
            ball (F left).operation.center (F left).operation.radius ∧
          (F left).operation.value (mixedUndampedEndpointArguments C U.cut left
            (sequence (V.subsequence (Q.subsequence n)))) =
            K.solution (sequence (V.subsequence (Q.subsequence n)))
              (mixedEndpointTime (mixedReciprocalCut U.cut
                (C.layout (sequence (V.subsequence (Q.subsequence n)))).1
                (C.layout (sequence (V.subsequence (Q.subsequence n)))).2.1) left 1)

/-- Both ordinary endpoints and the large middle use one compatible
actual sequence. The same source, library and independent middle room
survive the endpoint selection. Both endpoint values are identified
directly with the original path, without old endpoint admission.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789,838–871. -/
theorem mixed_undamped_actual_positive_endpoints
    (U : MixedUndampedPreparedSource C V limit r rates) (hr : 0 < r)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (middle : U.MiddleCallRoom) : U.FiniteEndpointOperations := by
  obtain ⟨Q,tail,⟨room⟩⟩ := middle
  obtain ⟨σ,hσ,F,hconv,hball⟩ := mixed_undamped_positive_endpoint_operations U hr working Q
    (fun n => (tail n).1)
  let Q' := Q.reindex σ hσ
  let room' := terminalCallRoom_subsequence U.middleCall
    (fun n => mixedUndampedMiddleAnchor C U.cut Q.swapped (sequence (V.subsequence (Q.subsequence n))))
    σ hσ.tendsto_atTop room
  refine ⟨Q',room',F,hconv,?_⟩
  intro n
  refine ⟨(tail (σ n)).1,(tail (σ n)).2,?_⟩
  intro left
  refine ⟨hball n left,?_⟩
  let x := sequence (V.subsequence (Q'.subsequence n))
  let δ := mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1
  have had := (C.admitted _).mp (Q'.admitted n)
  have hδ : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨(mixedReciprocalCut_bounds U.cut _ _ U.cut_positive.le had.1 had.2.1).1,
      (show δ < 1/2 from (tail (σ n)).1).le.trans (by norm_num)⟩
  apply (F left).endpoint_identity δ left x (Q'.admitted n) hδ
  exact ball_subset_ball (by linarith [(F left).operation.radius_positive]) (hball n left)

end Hilbert16.RawPackets
