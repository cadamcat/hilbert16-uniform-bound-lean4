import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedRecut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedCutStates
/-! # Actual cut-state margins on the same previously chosen source -/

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

end Hilbert16.RawPackets
