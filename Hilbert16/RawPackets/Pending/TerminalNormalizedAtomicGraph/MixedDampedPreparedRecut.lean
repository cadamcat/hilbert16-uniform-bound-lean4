import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedCutProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalEndpointLimits
/-! # Enlarging a reciprocal cut while retaining its actual source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {limit : Space a}

/-- Enlarging the cut keeps the SAME previously chosen source and
ordinary center, while preserving all profile, parameter and clock
properties. Source: 08-mixed.tex:3–39; 10-terminal.tex:973–1029. -/
def MixedDampedPreparedSource.recut (V : MixedDampedPreparedSource C sequence limit)
    (hdamp : S.damped = true) (admitted : ∀ n, sequence n ∈ K.domain)
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (ratio : (∃ r : ℝ, 0 ≤ r ∧ Tendsto
      (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r)) ∨
      Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop atTop)
    (A : ℝ) (hA : V.cut ≤ A) : MixedDampedPreparedSource C sequence limit := by
  have hA₀ := V.cut_positive.trans_le hA
  have hsmall : C.amplitude*Real.exp (-S.fastLower*A) < V.source.room.amp/2 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hA S.fastLower_positive.le]))
      C.amplitude_positive.le).trans_lt V.amplitude_margin
  have positive (n : ℕ) : 0 < (C.layout (sequence n)).1 ∧ 0 < (C.layout (sequence n)).2.1 :=
    ⟨((C.admitted _).mp (admitted n)).1,((C.admitted _).mp (admitted n)).2.1⟩
  have hm := mixedReciprocalMiddle_large A _ _ positive largeL largeW
  refine ⟨V.parameter_bound,V.source,A,hA₀,hsmall,V.parameter_converges,V.parameter_margin,?_,
    mixedReciprocalCut_tendsto A _ _ largeL largeW,hm.1,hm.2,
    mixed_reciprocal_endpoint_regime A hA₀ _ _ positive ratio⟩
  intro x hx
  have h := mixed_damped_reciprocal_cut_profiles C hdamp A hA₀.le hx
  exact ⟨h.1.trans_lt hsmall,h.2.trans_lt hsmall⟩

theorem MixedDampedPreparedSource.recut_source (V : MixedDampedPreparedSource C sequence limit)
    (hdamp : S.damped = true) (admitted : ∀ n, sequence n ∈ K.domain)
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (ratio : (∃ r : ℝ, 0 ≤ r ∧ Tendsto
      (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r)) ∨
      Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop atTop)
    (A : ℝ) (hA : V.cut ≤ A) :
    (V.recut hdamp admitted largeL largeW ratio A hA).source = V.source := rfl

end Hilbert16.RawPackets
