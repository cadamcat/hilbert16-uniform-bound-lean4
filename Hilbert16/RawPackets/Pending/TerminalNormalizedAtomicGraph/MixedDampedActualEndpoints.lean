import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallRegimeSubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedActualCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedEndpointAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedEndpointIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedStateSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Compatible actual endpoint pullbacks with the same mixed middle room -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {limit : Space a}

def MixedDampedPreparedSource.EndpointPullbacks
    (V : MixedDampedPreparedSource C sequence limit) : Prop :=
  ∃ Q : MixedAuxiliaryRegimeSelection C sequence,
    Nonempty (LargeTerminalCallRoom V.middleCall
      (fun n => mixedDampedMiddleAnchor C V.cut Q.swapped (sequence (Q.subsequence n)))) ∧
    ∀ n, mixedReciprocalCut V.cut (C.layout (sequence (Q.subsequence n))).1
      (C.layout (sequence (Q.subsequence n))).2.1 < 1/2 ∧
      mixedDampedMiddleArguments (S := S) C V.cut (sequence (Q.subsequence n)) ∈ V.source.room.kernel.domain ∧
      V.EndpointIdentity (sequence (Q.subsequence n))

/-- Restrict the already selected actual middle room to one common
tail with both old-kernel endpoint admissions and whole-flow identities.
The actual auxiliary graph, source, cut, ordinary ball and clock chamber
are retained; only the sequence is restricted.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_damped_actual_endpoint_pullbacks
    (V : MixedDampedPreparedSource C sequence limit)
    (margins : MixedDampedCutStateMargins C V) (admitted : ∀ n, sequence n ∈ K.domain)
    (middle : V.MiddleCallRoom) : V.EndpointPullbacks := by
  obtain ⟨Q,tail,⟨room⟩⟩ := middle
  have he := Q.strictMono.tendsto_atTop.eventually
    (mixed_damped_endpoint_arguments_admitted V margins admitted)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let σ : ℕ → ℕ := fun n => n+N
  have hσ : StrictMono σ := fun _ _ h => Nat.add_lt_add_right h N
  let Q' := Q.reindex σ hσ
  have room' := terminalCallRoom_subsequence V.middleCall
    (fun n => mixedDampedMiddleAnchor C V.cut Q.swapped (sequence (Q.subsequence n)))
    σ hσ.tendsto_atTop room
  refine ⟨Q',⟨room'⟩,?_⟩
  intro n
  exact ⟨(tail (σ n)).1,(tail (σ n)).2,
    mixed_damped_endpoint_identity V _ (admitted _) (tail (σ n)).1 (tail (σ n)).2
      (hN (σ n) (by dsimp only [σ]; omega))⟩

end Hilbert16.RawPackets
