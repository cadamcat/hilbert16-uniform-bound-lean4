import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.LayerRoomConcretePlanSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFastCenteredField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedInitialStripLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerActualCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerActualCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.PrimitiveLibrarySourceRetention
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Integer mixed sources with concrete plan sources

The one-rate room uses the same bounds as the cohort source. The concrete
plan is the plan of that library, and the admitted call keeps it.
Source: 07-regular.tex:68–81,334–679; 10-terminal.tex:973–1029;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

theorem mixed_integer_source_with_forwardPlan {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) :
    ∃ Q : MixedIntegerSource R N, PrimitiveLibraryForwardPlanSources Q.library := by
  let T := R.integerSpec N
  obtain ⟨θ, a, i, p, hθ, ha, hi, hp, hlib⟩ := layer_room_library_with_forwardPlanSources_and_sourceRetention T
  obtain ⟨M, hMt, hMa, hMi, hMp⟩ := LayerRoom.exists_le T (R.integerSpec_base_zero N) θ a
    (min i (T.base.stateRadius / 2)) (min p (T.base.parameterRadius / 2))
    (by linarith) ha (lt_min hi (half_pos T.base.stateRadius_positive))
    ((min_le_right _ _).trans_lt (half_lt_self T.base.stateRadius_positive))
    (lt_min hp (half_pos T.base.parameterRadius_positive))
    ((min_le_right _ _).trans_lt (half_lt_self T.base.parameterRadius_positive))
  have hM : 0 < M.thr := by rw [hMt]; linarith
  obtain ⟨L, hL, _⟩ := hlib M hM (by rw [hMt]) hMa (by rw [hMi]; exact min_le_left _ _)
    (by rw [hMp]; exact min_le_left _ _)
  exact ⟨⟨M, hM, by rw [hMt]; exact hθ, L, hL.forwardCohorts.cohortSources⟩, hL⟩
theorem mixed_integer_source_with_concretePlan {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) :
    ∃ Q : MixedIntegerSource R N, PrimitiveLibraryConcretePlanSources Q.library := by
  obtain ⟨Q, forward⟩ := mixed_integer_source_with_forwardPlan R N
  exact ⟨Q, forward.concretePlans⟩

theorem mixed_bounded_W_actual_source_call_forwardPlan {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 limit))
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) (W : ℝ)
    (hξ : Tendsto (fun n => mixedBoundedWParameters C (sequence n)) atTop
      (𝓝 (mixedBoundedWParameter S W (C.layout limit).2.2.1 (C.layout limit).2.2.2.1
        (C.layout limit).2.2.2.2.2)))
    (data : MixedFastCenteredFieldData C N sequence limit W) :
    ∃ V : MixedIntegerActualCall C N sequence
      (mixedBoundedWParameter S W (C.layout limit).2.2.1 (C.layout limit).2.2.2.1
        (C.layout limit).2.2.2.2.2),
      PrimitiveLibraryForwardPlanSources V.source.library := by
  obtain ⟨_, z, v, _, _, _, _, _, _, _, hv, _, _, _, hstate, hgauge, ⟨R⟩⟩ := data
  obtain ⟨Q, hQ⟩ := mixed_integer_source_with_forwardPlan R N
  obtain ⟨A, hA, hmargin, hinput, hprofiles, hq, hparam, hi, hadmit⟩ :=
    mixed_integer_source_fixed_cut C N sequence admitted large z v hv hgauge hξ R Q
  exact ⟨{ center := v + S.stateCenter
           center_room := hstate
           fieldRoom := R
           source := Q
           cut := A
           cut_positive := hA
           profile_margin := hmargin
           profiles := hprofiles
           residual_large := hq
           ordinary_converges := hparam
           inputLimit := z A - v
           input_margin := hinput
           input_converges := hi
           admitted := hadmit
           independent_room := mixed_integer_actual_call_room C R N Q sequence admitted limit converges
             large A hA.le (hmargin.trans (half_lt_self Q.room.amp_pos)) hparam (z A - v)
             (hinput.trans (half_lt_self Q.room.inRad_pos)) hi }, hQ⟩

theorem mixed_bounded_W_actual_source_call_concrete {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 limit))
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) (W : ℝ)
    (hξ : Tendsto (fun n => mixedBoundedWParameters C (sequence n)) atTop
      (𝓝 (mixedBoundedWParameter S W (C.layout limit).2.2.1 (C.layout limit).2.2.2.1
        (C.layout limit).2.2.2.2.2)))
    (data : MixedFastCenteredFieldData C N sequence limit W) :
    ∃ V : MixedIntegerActualCall C N sequence
      (mixedBoundedWParameter S W (C.layout limit).2.2.1 (C.layout limit).2.2.2.1
        (C.layout limit).2.2.2.2.2),
      PrimitiveLibraryConcretePlanSources V.source.library := by
  obtain ⟨Q, forward⟩ := mixed_bounded_W_actual_source_call_forwardPlan C N sequence admitted limit converges large W hξ data
  exact ⟨Q, forward.concretePlans⟩

end Hilbert16.RawPackets
