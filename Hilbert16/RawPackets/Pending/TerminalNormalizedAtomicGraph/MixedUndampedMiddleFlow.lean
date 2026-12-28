import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedFieldTransport
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Whole-flow identities for the same recentered undamped middle source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}

theorem MixedUndampedPreparedSource.middle_derivative
    (U : MixedUndampedPreparedSource C V limit r rates) (hdamp : S.damped = false)
    (x : Space a) (hnew : mixedUndampedMiddleArguments (S := S) C U.cut x ∈ U.source.room.kernel.domain)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u => U.source.room.kernel.solution (mixedUndampedMiddleArguments (S := S) C U.cut x) u-S.stateCenter)
      (mixedFiniteField S ((mixedEquiv _ _ _) (mixedUndampedMiddleArguments (S := S) C U.cut x),t,
        U.source.room.kernel.solution (mixedUndampedMiddleArguments (S := S) C U.cut x) t-S.stateCenter)) t := by
  let T := mixedUndampedRecenteredSpec S r rates V.center V.center_room
    (C.layout limit).2.2.2.2.2 C.parameterSlack C.parameterSlack_small U.parameter_bound
  have hd := mixedFiniteField_original_derivative (U.source.room.certificate U.source.undamped) _ hnew t ht
  change HasDerivAt
    (fun u => U.source.room.kernel.solution (mixedUndampedMiddleArguments (S := S) C U.cut x) u-V.center)
    (mixedFiniteField T ((mixedEquiv _ _ _) (mixedUndampedMiddleArguments (S := S) C U.cut x),t,
      U.source.room.kernel.solution (mixedUndampedMiddleArguments (S := S) C U.cut x) t-V.center)) t at hd
  have he := mixedUndampedRecenteredField S r rates V.center V.center_room
    (C.layout limit).2.2.2.2.2 C.parameterSlack C.parameterSlack_small U.parameter_bound hdamp
    ((mixedEquiv _ _ _) (mixedUndampedMiddleArguments (S := S) C U.cut x)) t
    (U.source.room.kernel.solution (mixedUndampedMiddleArguments (S := S) C U.cut x) t)
  change mixedFiniteField T _ = _ at he
  rw [he] at hd
  convert hd.add_const (V.center-S.stateCenter) using 1
  funext u
  ring

/-- The source trajectory lies in the original broad analytic field
domain. The smaller source input radius is not imposed on that domain.
Source: 10-terminal.tex:973–1029. -/
theorem MixedUndampedPreparedSource.middle_trajectory_domain
    (U : MixedUndampedPreparedSource C V limit r rates)
    (x : Space a) (hnew : mixedUndampedMiddleArguments (S := S) C U.cut x ∈ U.source.room.kernel.domain)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((mixedEquiv _ _ _) (mixedUndampedMiddleArguments (S := S) C U.cut x),t,
      U.source.room.kernel.solution (mixedUndampedMiddleArguments (S := S) C U.cut x) t-S.stateCenter) ∈
        mixedFiniteDomain S := by
  let T := mixedUndampedRecenteredSpec S r rates V.center V.center_room
    (C.layout limit).2.2.2.2.2 C.parameterSlack C.parameterSlack_small U.parameter_bound
  have hh := mixedFiniteField_original_domain (U.source.room.certificate U.source.undamped) _ hnew t _ ht
    ((U.source.room.certificate U.source.undamped).trajectory_room _ hnew t ht)
  change ((mixedEquiv _ _ _) (mixedUndampedMiddleArguments (S := S) C U.cut x),t,
    U.source.room.kernel.solution (mixedUndampedMiddleArguments (S := S) C U.cut x) t-V.center) ∈ mixedFiniteDomain T at hh
  change complexify (mixedFiniteArgument T
    ((mixedEquiv _ _ _) (mixedUndampedMiddleArguments (S := S) C U.cut x),t,
      U.source.room.kernel.solution (mixedUndampedMiddleArguments (S := S) C U.cut x) t-V.center)) ∈ S.field.domain at hh
  change complexify (mixedFiniteArgument S
    ((mixedEquiv _ _ _) (mixedUndampedMiddleArguments (S := S) C U.cut x),t,
      U.source.room.kernel.solution (mixedUndampedMiddleArguments (S := S) C U.cut x) t-S.stateCenter)) ∈ S.field.domain
  rw [mixedUndampedRecenteredArgument S r rates V.center V.center_room
    (C.layout limit).2.2.2.2.2 C.parameterSlack C.parameterSlack_small U.parameter_bound] at hh
  exact hh

/-- The actual numerical source agrees with the complete original middle
trajectory throughout the original open analytic domain. This identity
uses only admission of its initial tuple, not a source-state service.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_undamped_middle_flow_identity
    (U : MixedUndampedPreparedSource C V limit r rates) (hdamp : S.damped = false)
    (x : Space a) (hx : x ∈ K.domain)
    (hcut : mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1 ≤ 1/2)
    (hnew : mixedUndampedMiddleArguments (S := S) C U.cut x ∈ U.source.room.kernel.domain) :
    EqOn (U.source.room.kernel.solution (mixedUndampedMiddleArguments (S := S) C U.cut x))
      (fun t => K.solution x (layerMiddleTime
        (mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) t)) (Icc (0 : ℝ) 1) := by
  have hnewder := U.middle_derivative hdamp x hnew
  have holdder := mixed_damped_middle_original_derivative C U.cut U.cut_positive.le x hx hcut
  have hinit : U.source.room.kernel.solution (mixedUndampedMiddleArguments (S := S) C U.cut x) 0 =
      K.solution x (mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) := by
    rw [U.source.room.kernel.solution_initial _ hnew]
    have hi := (U.source.room.certificate U.source.undamped).input_identity _ hnew
    change U.source.room.kernel.input (mixedUndampedMiddleArguments (S := S) C U.cut x) =
      ((mixedEquiv _ _ _) (mixedUndampedMiddleArguments (S := S) C U.cut x)).2.2.2.2.1 at hi
    rw [hi,mixedUndampedMiddleArguments,ContinuousLinearEquiv.apply_symm_apply]
  have hinitcenter := congrArg (fun z => z-S.stateCenter) hinit
  have heq := Hilbert16.Flows.eqOn_Icc_of_analytic_right
    (Hilbert16.Flows.analyticOnNhd_slice (mixedFiniteField_analytic S)
      ((mixedEquiv _ _ _) (mixedUndampedMiddleArguments (S := S) C U.cut x)))
    (HasDerivAt.continuousOn hnewder) (U.middle_trajectory_domain x hnew)
    (fun t ht => (hnewder t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (HasDerivAt.continuousOn holdder)
    (fun t ht => (holdder t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simpa only [layerMiddleTime,mul_zero,add_zero] using hinitcenter)
  intro t ht
  have h := heq ht
  dsimp only at h
  linarith only [h]

theorem mixed_undamped_middle_transfer_identity
    (U : MixedUndampedPreparedSource C V limit r rates) (hdamp : S.damped = false)
    (x : Space a) (hx : x ∈ K.domain)
    (hcut : mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1 ≤ 1/2)
    (hnew : mixedUndampedMiddleArguments (S := S) C U.cut x ∈ U.source.room.kernel.domain) :
    U.source.room.kernel.transfer (mixedUndampedMiddleArguments (S := S) C U.cut x) =
      K.solution x (1-mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) := by
  have h := mixed_undamped_middle_flow_identity U hdamp x hx hcut hnew (by norm_num : (1 : ℝ) ∈ Icc 0 1)
  exact (U.source.room.kernel.transfer_identity _ hnew).trans
    (by simpa only [(layerMiddleTime_endpoints _).2] using h)

end Hilbert16.RawPackets
