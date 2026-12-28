import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedEndpointAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointOriginalFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # First, middle and last actual mixed transfer identities -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {limit : Space a}

def MixedDampedPreparedSource.EndpointIdentity
    (V : MixedDampedPreparedSource C sequence limit) (x : Space a) : Prop :=
  (∀ left : Bool,
    mixedDampedEndpointArguments C V.cut left x ∈ K.domain ∧
    EqOn (K.solution (mixedDampedEndpointArguments C V.cut left x))
      (fun t => K.solution x (mixedEndpointTime
        (mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1) left t)) (Icc (0 : ℝ) 1) ∧
    K.transfer (mixedDampedEndpointArguments C V.cut left x) =
      K.solution x (mixedEndpointTime (mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1) left 1)) ∧
  K.transfer (mixedDampedEndpointArguments C V.cut true x) =
    K.solution x (mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1) ∧
  K.transfer (mixedDampedEndpointArguments C V.cut false x) = K.transfer x ∧
  K.input (mixedDampedEndpointArguments C V.cut false x) =
    V.source.room.kernel.transfer (mixedDampedMiddleArguments (S := S) C V.cut x)

/-- Both endpoint kernels are the original kernel with exact translated
arguments. Their transfers give the first cut state and original final
state; the last input is the transfer of the SAME middle source.
The whole endpoint identities hold on each admitted old argument before
any argument graph is substituted.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_damped_endpoint_identity (V : MixedDampedPreparedSource C sequence limit)
    (x : Space a) (hx : x ∈ K.domain)
    (hcut : mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 < 1/2)
    (hmiddle : mixedDampedMiddleArguments (S := S) C V.cut x ∈ V.source.room.kernel.domain)
    (hend : ∀ left : Bool, mixedDampedEndpointArguments C V.cut left x ∈ K.domain) :
    V.EndpointIdentity x := by
  let δ := mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1
  have had := (C.admitted x).mp hx
  have hδ : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨(mixedReciprocalCut_bounds V.cut _ _ V.cut_positive.le had.1 had.2.1).1,by linarith only [hcut]⟩
  have ht (left : Bool) : K.transfer (mixedDampedEndpointArguments C V.cut left x) =
      K.solution x (mixedEndpointTime δ left 1) :=
    mixed_endpoint_transfer_identity C δ left x hx hδ (hend left)
  refine ⟨fun left => ⟨hend left,mixed_endpoint_flow_identity C δ left x hx hδ (hend left),ht left⟩,
    ?_,?_,?_⟩
  · simpa only [(mixedEndpointTime_endpoints δ).2.1] using ht true
  · have hlast : K.transfer (mixedDampedEndpointArguments C V.cut false x) = K.solution x 1 := by
      simpa only [(mixedEndpointTime_endpoints δ).2.2.2] using ht false
    exact hlast.trans (K.transfer_identity x hx).symm
  · have hi : K.input (mixedDampedEndpointArguments C V.cut false x) = K.solution x (1-δ) := by
      rw [C.input_identity _ (hend false)]
      change (C.layout (mixedDampedEndpointArguments C V.cut false x)).2.2.2.2.1 = _
      rw [mixedDampedEndpointArguments,mixedEndpointArguments_layout]
      exact congrArg (K.solution x) (mixedEndpointTime_endpoints δ).2.2.1
    exact hi.trans (mixed_damped_middle_transfer_identity V x hx hcut.le hmiddle).symm

end Hilbert16.RawPackets
