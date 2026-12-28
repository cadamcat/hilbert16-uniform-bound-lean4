import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryActualNormalization
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Whole old middle paths and transfers in the same shifted-clock source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryFiniteSource D limit)

namespace MixedBoundaryFiniteSource

def stateArguments (A : ℝ) (x : Space a) (z : ℝ) : LayerPoint (F.fieldRoom.integerSpec F.normalization) :=
  mixedIntegerStateArguments D.referenceCertificate F.fieldRoom F.normalization A (D.referencePoint x) z

/-- The actual old cut state occupies the independent input-state slot
of the same selected source. -/
theorem stateArguments_actual (A : ℝ) (x : Space a) :
    F.stateArguments A x (K.solution x (F.shift A x)) = F.arguments A x := by
  unfold stateArguments mixedIntegerStateArguments
  rw [D.reference_layout,D.reference_parameters]
  rfl

/-- The selected source equals the entire old middle path throughout
its common independent old domain. Only the new source trajectory uses
its numerical input room. Source: 10-terminal.tex:890–945,973–1029. -/
theorem whole_flow (A : ℝ) (hA : 0 ≤ A) {x : Space a} (hx : x ∈ K.domain)
    (hcut : 2*A ≤ F.clock x) (hnew : F.arguments A x ∈ F.source.room.kernel.domain) :
    EqOn (F.source.room.kernel.solution (F.arguments A x))
      (fun t => K.solution x (layerMiddleTime (F.shift A x) t)-F.interior.center) (Icc (0 : ℝ) 1) := by
  obtain ⟨hL,hW,he,hd,hη⟩ := D.reference_bounds hx
  have hcut' : 2*A ≤ F.normalization.clock (D.referenceCertificate.layout (D.referencePoint x)).1 := by
    rw [D.reference_layout]
    exact hcut
  have hder : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u => K.solution x u-D.spec.stateCenter)
        (mixedFiniteField D.spec (D.referenceCertificate.layout (D.referencePoint x),s,
          K.solution x s-D.spec.stateCenter)) s := by
    intro s hs
    rw [D.reference_layout]
    exact (D.original_path hx s hs).1
  have hnew' : mixedIntegerStateArguments D.referenceCertificate F.fieldRoom F.normalization A
      (D.referencePoint x) (K.solution x
        (A/F.normalization.clock (D.referenceCertificate.layout (D.referencePoint x)).1)) ∈ F.source.room.kernel.domain := by
    rw [D.reference_layout]
    change F.stateArguments A x (K.solution x (F.shift A x)) ∈ _
    rw [F.stateArguments_actual]
    exact hnew
  have h := mixed_integer_state_flow_identity D.referenceCertificate F.fieldRoom F.normalization F.source
    D.bounded_rates rfl A hA (D.referencePoint x) hL hW he hd hη hcut' (K.solution x)
      hder (C.trajectory_room x hx) hnew'
  simp only [D.reference_layout] at h
  change EqOn (F.source.room.kernel.solution (F.stateArguments A x (K.solution x (F.shift A x))))
    (fun t => K.solution x (layerMiddleTime (F.shift A x) t)-F.interior.center) (Icc (0 : ℝ) 1) at h
  rwa [F.stateArguments_actual] at h

/-- The whole source solution reconstructs the original independent
state, with the same center and cut. -/
theorem whole_reconstruction (A : ℝ) (hA : 0 ≤ A) {x : Space a} (hx : x ∈ K.domain)
    (hcut : 2*A ≤ F.clock x) (hnew : F.arguments A x ∈ F.source.room.kernel.domain) :
    EqOn (fun t => F.source.room.kernel.solution (F.arguments A x) t+F.interior.center)
      (fun t => K.solution x (layerMiddleTime (F.shift A x) t)) (Icc (0 : ℝ) 1) := by
  intro t ht
  have h := F.whole_flow A hA hx hcut hnew ht
  exact (congrArg (fun y : ℝ => y+F.interior.center) h).trans (sub_add_cancel _ _)

/-- The same source transfer is the old state at the last middle
endpoint, before the final ordinary operation.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem middle_transfer (A : ℝ) (hA : 0 ≤ A) {x : Space a} (hx : x ∈ K.domain)
    (hcut : 2*A ≤ F.clock x) (hnew : F.arguments A x ∈ F.source.room.kernel.domain) :
    F.source.room.kernel.transfer (F.arguments A x)+F.interior.center = K.solution x (1-F.shift A x) := by
  rw [F.source.room.kernel.transfer_identity _ hnew]
  have h := F.whole_reconstruction A hA hx hcut hnew (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  simpa only [(layerMiddleTime_endpoints _).2] using h

end MixedBoundaryFiniteSource
end Hilbert16.RawPackets
