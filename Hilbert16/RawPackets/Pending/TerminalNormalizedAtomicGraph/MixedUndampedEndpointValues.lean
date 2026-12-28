import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The ordinary endpoint values and the same middle source are tied -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}

/-- On every old admitted argument satisfying the actual operation
guards, the first ordinary value is the first cut state, the last is
the old transfer, and the last input equals the SAME middle transfer.
These are broad old-domain identities, not only sequential equalities.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_undamped_ordinary_endpoint_values
    (U : MixedUndampedPreparedSource C V limit r rates) (whole : U.WholeMiddle)
    (F : Bool → MixedFiniteFlowOperation C) (x : Space a) (hx : x ∈ K.domain)
    (hcut : mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1 < 1/2)
    (hmiddle : mixedUndampedMiddleArguments (S := S) C U.cut x ∈ U.source.room.kernel.domain)
    (hend : ∀ left, mixedUndampedEndpointArguments C U.cut left x ∈
      ball (F left).operation.center (2*(F left).operation.radius)) :
    (F true).operation.value (mixedUndampedEndpointArguments C U.cut true x) =
      K.solution x (mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) ∧
    (F false).operation.value (mixedUndampedEndpointArguments C U.cut false x) = K.transfer x ∧
    (C.layout (mixedUndampedEndpointArguments C U.cut false x)).2.2.2.2.1 =
      U.source.room.kernel.transfer (mixedUndampedMiddleArguments (S := S) C U.cut x) := by
  let δ := mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1
  have had := (C.admitted _).mp hx
  have hδ : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨(mixedReciprocalCut_bounds U.cut _ _ U.cut_positive.le had.1 had.2.1).1,
      by linarith only [hcut]⟩
  have hfirst := (F true).endpoint_identity δ true x hx hδ (hend true)
  have hlast := (F false).endpoint_identity δ false x hx hδ (hend false)
  refine ⟨?_,?_,?_⟩
  · change (F true).operation.value (mixedEndpointArguments C δ true x
      (K.solution x (mixedEndpointTime δ true 0))) = K.solution x δ
    exact hfirst.trans (congrArg (K.solution x) (mixedEndpointTime_endpoints δ).2.1)
  · change (F false).operation.value (mixedEndpointArguments C δ false x
      (K.solution x (mixedEndpointTime δ false 0))) = K.transfer x
    exact hlast.trans ((congrArg (K.solution x) (mixedEndpointTime_endpoints δ).2.2.2).trans
      (K.transfer_identity x hx).symm)
  · change (C.layout (mixedEndpointArguments C δ false x
      (K.solution x (mixedEndpointTime δ false 0)))).2.2.2.2.1 = _
    rw [mixedEndpointArguments_layout]
    change K.solution x (mixedEndpointTime δ false 0) = _
    rw [(mixedEndpointTime_endpoints δ).2.2.1]
    exact (whole x hx hcut.le hmiddle).2.1.symm

end Hilbert16.RawPackets
