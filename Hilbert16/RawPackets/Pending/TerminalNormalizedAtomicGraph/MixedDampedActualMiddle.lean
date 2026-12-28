import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedActualOrdinaryRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedStateSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Actual source data retain the whole original damped middle flow -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {limit : Space a}

def MixedDampedPreparedSource.WholeMiddle (V : MixedDampedPreparedSource C sequence limit) : Prop :=
  ∀ x ∈ K.domain,
    mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 ≤ 1/2 →
    mixedDampedMiddleArguments (S := S) C V.cut x ∈ V.source.room.kernel.domain →
    EqOn (V.source.room.kernel.solution (mixedDampedMiddleArguments (S := S) C V.cut x))
      (fun t => K.solution x
        (layerMiddleTime (mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1) t)) (Icc (0 : ℝ) 1) ∧
    V.source.room.kernel.transfer (mixedDampedMiddleArguments (S := S) C V.cut x) =
      K.solution x (1-mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      (((mixedEquiv _ _ _) (mixedDampedMiddleArguments (S := S) C V.cut x),t,
        K.solution x (layerMiddleTime (mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1) t)-S.stateCenter) ∈
          mixedFiniteDomain S) ∧
      (((mixedEquiv _ _ _) (mixedDampedMiddleArguments (S := S) C V.cut x),t,
        V.source.room.kernel.solution (mixedDampedMiddleArguments (S := S) C V.cut x) t-S.stateCenter) ∈
          mixedFiniteDomain S)

/-- Actual admitted old arguments retain the entire SAME-source
middle flow and both broad analytic domain links. Openness in the old
arguments will follow after representing the cut state analytically.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixed_damped_actual_whole_middle (V : MixedDampedPreparedSource C sequence limit) :
    V.WholeMiddle := by
  intro x hx hcut hnew
  exact ⟨mixed_damped_middle_flow_identity V x hx hcut hnew,
    mixed_damped_middle_transfer_identity V x hx hcut hnew,
    fun t ht => ⟨mixed_damped_middle_original_domain C V.cut V.cut_positive.le x hx hcut t ht,
      V.middle_trajectory_domain x hnew t ht⟩⟩

/-- The original inputs produce ONE source, cut, actual state margins,
admitted middle arguments, compact ordinary limit and full numerical
independent room, together with the whole middle flow identity. No
source, room, limiting state or flow service is an input.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_damped_original_middle_data
    (C : MixedCertificate K S) (hdamp : S.damped = true)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (ratio : (∃ r : ℝ, 0 ≤ r ∧ Tendsto
      (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r)) ∨
      Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop atTop) :
    ∃ V : MixedDampedPreparedSource C sequence limit, MixedDampedCutStateMargins C V ∧
      (∀ᶠ n in atTop, mixedDampedMiddleArguments (S := S) C V.cut (sequence n) ∈ V.source.room.kernel.domain) ∧
      V.WholeMiddle ∧ V.MiddleOrdinaryRoom := by
  obtain ⟨V,hmargins⟩ := mixed_damped_original_state_source C hdamp working sequence admitted
    limit converges largeL largeW ratio
  exact ⟨V,hmargins,mixed_damped_middle_arguments_admitted C hdamp V hmargins admitted,
    mixed_damped_actual_whole_middle V,mixed_damped_actual_middle_ordinary_room V hmargins admitted⟩

end Hilbert16.RawPackets
