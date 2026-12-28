import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedCutStates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedRecut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
/-! # Actual cut-state margins on the same previously chosen source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {sequence : ℕ → Space a} {limit : Space a}

def MixedDampedCutStateMargins (V : MixedDampedPreparedSource C sequence limit) : Prop :=
  ∀ᶠ n in atTop,
    let s := mixedReciprocalCut V.cut (C.layout (sequence n)).1 (C.layout (sequence n)).2.1
    s < 1/2 ∧ |K.solution (sequence n) s| < V.source.room.inRad/2 ∧
      |K.solution (sequence n) s| < C.inputRadius/2 ∧
      |K.solution (sequence n) (1-s)| < V.source.room.inRad/2 ∧
      |K.solution (sequence n) (1-s)| < C.inputRadius/2

/-- Starting with an actual prepared source, enlarge only its cut until
both original states enter strict half-input margins. The returned
source is literally the original source, including its library and
cohort sources. Source: 08-mixed.tex:3–65; 10-terminal.tex:973–1029. -/
theorem mixed_damped_prepared_source_state_cut
    (V : MixedDampedPreparedSource C sequence limit)
    (hdamp : S.damped = true) (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (ratio : (∃ r : ℝ, 0 ≤ r ∧ Tendsto
      (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r)) ∨
      Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop atTop) :
    ∃ V' : MixedDampedPreparedSource C sequence limit,
      V'.source = V.source ∧ V.cut ≤ V'.cut ∧ MixedDampedCutStateMargins C V' := by
  let ε := min V.source.room.inRad C.inputRadius/2
  have hε : 0 < ε := half_pos (lt_min V.source.room.inRad_pos C.inputRadius_positive)
  have hε₁ : ε ≤ V.source.room.inRad/2 := by
    dsimp only [ε]
    linarith only [min_le_left V.source.room.inRad C.inputRadius]
  have hε₂ : ε ≤ C.inputRadius/2 := by
    dsimp only [ε]
    linarith only [min_le_right V.source.room.inRad C.inputRadius]
  obtain ⟨A,hA,hA₀,hstates⟩ := mixed_damped_reciprocal_states_small C hdamp working
    sequence admitted largeL largeW V.cut ε hε
  let V' := V.recut hdamp admitted largeL largeW ratio A hA
  refine ⟨V',rfl,hA,?_⟩
  filter_upwards [hstates] with n hn
  exact ⟨hn.1,hn.2.1.trans_le hε₁,hn.2.1.trans_le hε₂,
    hn.2.2.trans_le hε₁,hn.2.2.trans_le hε₂⟩

/-- Original terminal data construct one canonical source BEFORE the
cut, then place both actual cut states in that SAME source's fixed
input room. No new state or source hypothesis is needed.
Source: 08-mixed.tex:3–65; 10-terminal.tex:890–945,973–1029. -/
theorem mixed_damped_original_state_source (hdamp : S.damped = true)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (ratio : (∃ r : ℝ, 0 ≤ r ∧ Tendsto
      (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r)) ∨
      Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop atTop) :
    ∃ V : MixedDampedPreparedSource C sequence limit, MixedDampedCutStateMargins C V := by
  obtain ⟨V⟩ := mixed_damped_original_prepared_source C hdamp sequence admitted limit converges
    largeL largeW ratio
  obtain ⟨V',hsource,hcut,hmargins⟩ := mixed_damped_prepared_source_state_cut C V hdamp working
    admitted largeL largeW ratio
  exact ⟨V',hmargins⟩

end Hilbert16.RawPackets
