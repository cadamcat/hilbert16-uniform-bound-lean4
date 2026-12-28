import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedClockConeLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Original undamped inputs construct their actual source or a boundary rate -/

set_option autoImplicit false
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

/-- The actual finite slope is retained with either its same source-backed
middle construction or a zero-rate witness at a positive boundary slope. -/
def MixedUndampedOriginalSourceData (C : MixedCertificate K S) (sequence : ℕ → Space a)
    (limit : Space a) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧
    Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r) ∧
    ((∃ (rates : MixedUndampedSlopeData S r) (V : MixedUndampedInteriorCenter C sequence)
        (U : MixedUndampedPreparedSource C V limit r rates),
      (∀ᶠ n in atTop, mixedUndampedMiddleArguments (S := S) C U.cut (sequence (V.subsequence n)) ∈
        U.source.room.kernel.domain) ∧ U.WholeMiddle) ∨
      (0 < r ∧ ((∃ j, S.left.rate r j = 0) ∨ ∃ j, S.right.rate r j = 0)))

/-- Original admission and the actual already chosen state center produce
the same recentered field, numerical kernel, selected library and middle
identity. A positive boundary rate is retained explicitly for a subsequent
clock change. No source, room or flow service is supplied by the caller.
Source: 08-mixed.tex:18–39,54–65; 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778. -/
theorem mixed_undamped_actual_source_alternative
    (C : MixedCertificate K S) (hdamp : S.damped = false)
    {sequence : ℕ → Space a} (V : MixedUndampedInteriorCenter C sequence)
    (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (ratio : (∃ r : ℝ, 0 ≤ r ∧ Tendsto
      (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r)) ∨
      Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop atTop) :
    MixedUndampedOriginalSourceData C sequence limit := by
  have finite : ∃ r : ℝ, 0 ≤ r ∧ Tendsto
      (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r) := by
    rcases ratio with hf | hi
    · exact hf
    · have ht := mixed_original_infinite_ratio_damped C sequence admitted hi
      rw [hdamp] at ht
      contradiction
  obtain ⟨r,hr,hlim⟩ := finite
  refine ⟨r,hr,hlim,?_⟩
  rcases mixed_undamped_actual_slope_alternative C sequence admitted r hr hlim with hp | hb
  · obtain ⟨U⟩ := mixed_undamped_prepare_source C V admitted limit converges largeL largeW r hp hlim
    exact Or.inl ⟨hp,V,U,U.middle_admitted C admitted,mixed_undamped_actual_whole_middle U hdamp⟩
  · exact Or.inr hb

end Hilbert16.RawPackets
