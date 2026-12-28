import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Whole middle-flow identities on the original mixed analytic state domain -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {limit : Space a}

theorem MixedDampedPreparedSource.middle_derivative (V : MixedDampedPreparedSource C sequence limit)
    (x : Space a) (hnew : mixedDampedMiddleArguments (S := S) C V.cut x ∈ V.source.room.kernel.domain)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u => V.source.room.kernel.solution (mixedDampedMiddleArguments (S := S) C V.cut x) u-S.stateCenter)
      (mixedFiniteField S ((mixedEquiv _ _ _) (mixedDampedMiddleArguments (S := S) C V.cut x),t,
        V.source.room.kernel.solution (mixedDampedMiddleArguments (S := S) C V.cut x) t-S.stateCenter)) t :=
  mixedFiniteField_original_derivative (V.source.room.certificate V.source.damped) _ hnew t ht

/-- The actual source path lies in the same broad analytic field domain
used by the original middle path, without identifying the small input
radius with that analytic radius. Source: 10-terminal.tex:973–1029. -/
theorem MixedDampedPreparedSource.middle_trajectory_domain (V : MixedDampedPreparedSource C sequence limit)
    (x : Space a) (hnew : mixedDampedMiddleArguments (S := S) C V.cut x ∈ V.source.room.kernel.domain)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((mixedEquiv _ _ _) (mixedDampedMiddleArguments (S := S) C V.cut x),t,
      V.source.room.kernel.solution (mixedDampedMiddleArguments (S := S) C V.cut x) t-S.stateCenter) ∈
        mixedFiniteDomain S :=
  mixedFiniteField_original_domain (V.source.room.certificate V.source.damped) _ hnew t _ ht
    ((V.source.room.certificate V.source.damped).trajectory_room _ hnew t ht)

/-- The SAME source flow equals the whole original middle trajectory.
Uniqueness is applied in the broad original analytic field domain;
only its initial state uses the new source's input-state admission.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_damped_middle_flow_identity (V : MixedDampedPreparedSource C sequence limit)
    (x : Space a) (hx : x ∈ K.domain)
    (hcut : mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 ≤ 1/2)
    (hnew : mixedDampedMiddleArguments (S := S) C V.cut x ∈ V.source.room.kernel.domain) :
    EqOn (V.source.room.kernel.solution (mixedDampedMiddleArguments (S := S) C V.cut x))
      (fun t => K.solution x
        (layerMiddleTime (mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1) t))
      (Icc (0 : ℝ) 1) := by
  have hnewder := V.middle_derivative x hnew
  have holdder := mixed_damped_middle_original_derivative C V.cut V.cut_positive.le x hx hcut
  have hinit : V.source.room.kernel.solution (mixedDampedMiddleArguments (S := S) C V.cut x) 0 =
      K.solution x (mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1) := by
    rw [V.source.room.kernel.solution_initial _ hnew]
    have hi := (V.source.room.certificate V.source.damped).input_identity _ hnew
    change V.source.room.kernel.input (mixedDampedMiddleArguments (S := S) C V.cut x) =
      ((mixedEquiv _ _ _) (mixedDampedMiddleArguments (S := S) C V.cut x)).2.2.2.2.1 at hi
    rw [hi,mixedDampedMiddleArguments_layout C V.cut x (((C.admitted x).mp hx).1.ne')]
    rfl
  have hinitcenter := congrArg (fun z => z-S.stateCenter) hinit
  have heq := Hilbert16.Flows.eqOn_Icc_of_analytic_right
    (Hilbert16.Flows.analyticOnNhd_slice (mixedFiniteField_analytic S)
      ((mixedEquiv _ _ _) (mixedDampedMiddleArguments (S := S) C V.cut x)))
    (HasDerivAt.continuousOn hnewder) (V.middle_trajectory_domain x hnew)
    (fun t ht => (hnewder t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (HasDerivAt.continuousOn holdder)
    (fun t ht => (holdder t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simpa only [layerMiddleTime,mul_zero,add_zero] using hinitcenter)
  intro t ht
  have h := heq ht
  dsimp only at h
  linarith only [h]

theorem mixed_damped_middle_transfer_identity (V : MixedDampedPreparedSource C sequence limit)
    (x : Space a) (hx : x ∈ K.domain)
    (hcut : mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 ≤ 1/2)
    (hnew : mixedDampedMiddleArguments (S := S) C V.cut x ∈ V.source.room.kernel.domain) :
    V.source.room.kernel.transfer (mixedDampedMiddleArguments (S := S) C V.cut x) =
      K.solution x (1-mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1) := by
  have h := mixed_damped_middle_flow_identity V x hx hcut hnew (by norm_num : (1 : ℝ) ∈ Icc 0 1)
  exact (V.source.room.kernel.transfer_identity _ hnew).trans
    (by simpa only [(layerMiddleTime_endpoints _).2] using h)

end Hilbert16.RawPackets
