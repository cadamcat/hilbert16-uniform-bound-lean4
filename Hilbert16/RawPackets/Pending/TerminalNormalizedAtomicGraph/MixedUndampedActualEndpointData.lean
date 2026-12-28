import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointValues
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Actual source and ordinary endpoint data from original undamped inputs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def MixedUndampedOriginalSourceEndpointData {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a) (limit : Space a) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧
    Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r) ∧
    ((∃ (rates : MixedUndampedSlopeData S r) (V : MixedUndampedInteriorCenter C sequence)
        (U : MixedUndampedPreparedSource C V limit r rates),
      (∀ᶠ n in atTop, mixedUndampedMiddleArguments (S := S) C U.cut (sequence (V.subsequence n)) ∈
        U.source.room.kernel.domain) ∧ U.WholeMiddle ∧ U.MiddleCallRoom ∧
        (0 < r → U.FiniteEndpointOperations)) ∨
      (0 < r ∧ ((∃ j, S.left.rate r j = 0) ∨ ∃ j, S.right.rate r j = 0)))

/-- The original working room supplies both positive-slope ordinary
endpoints on the same actual source. No endpoint admission or extension
service is assumed, and zero-slope and positive zero-rate alternatives
are retained without strengthening their hypotheses.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789,838–871. -/
theorem mixed_undamped_actual_source_endpoint_data
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    {sequence : ℕ → Space a} {limit : Space a}
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (data : MixedUndampedOriginalSourceCallData C sequence limit) :
    MixedUndampedOriginalSourceEndpointData C sequence limit := by
  obtain ⟨r,hr,ratio,hdata⟩ := data
  refine ⟨r,hr,ratio,?_⟩
  rcases hdata with ⟨rates,V,U,ha,hw,hc⟩ | boundary
  · exact Or.inl ⟨rates,V,U,ha,hw,hc,fun hp => mixed_undamped_actual_positive_endpoints U hp working hc⟩
  · exact Or.inr boundary

end Hilbert16.RawPackets
