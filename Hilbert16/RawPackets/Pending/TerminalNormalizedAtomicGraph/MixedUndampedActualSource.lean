import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleFlow
/-! # Original undamped inputs construct their actual source or a boundary rate -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}

def MixedUndampedPreparedSource.WholeMiddle (U : MixedUndampedPreparedSource C V limit r rates) : Prop :=
  ∀ x ∈ K.domain,
    mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1 ≤ 1/2 →
    mixedUndampedMiddleArguments (S := S) C U.cut x ∈ U.source.room.kernel.domain →
    EqOn (U.source.room.kernel.solution (mixedUndampedMiddleArguments (S := S) C U.cut x))
      (fun t => K.solution x (layerMiddleTime
        (mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) t)) (Icc (0 : ℝ) 1) ∧
    U.source.room.kernel.transfer (mixedUndampedMiddleArguments (S := S) C U.cut x) =
      K.solution x (1-mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      (((mixedEquiv _ _ _) (mixedUndampedMiddleArguments (S := S) C U.cut x),t,
        K.solution x (layerMiddleTime (mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) t)-S.stateCenter) ∈
          mixedFiniteDomain S) ∧
      (((mixedEquiv _ _ _) (mixedUndampedMiddleArguments (S := S) C U.cut x),t,
        U.source.room.kernel.solution (mixedUndampedMiddleArguments (S := S) C U.cut x) t-S.stateCenter) ∈
          mixedFiniteDomain S)

theorem mixed_undamped_actual_whole_middle
    (U : MixedUndampedPreparedSource C V limit r rates) (hdamp : S.damped = false) :
    U.WholeMiddle := by
  intro x hx hcut hnew
  exact ⟨mixed_undamped_middle_flow_identity U hdamp x hx hcut hnew,
    mixed_undamped_middle_transfer_identity U hdamp x hx hcut hnew,
    fun t ht => ⟨mixed_damped_middle_original_domain C U.cut U.cut_positive.le x hx hcut t ht,
      U.middle_trajectory_domain x hnew t ht⟩⟩

end Hilbert16.RawPackets
