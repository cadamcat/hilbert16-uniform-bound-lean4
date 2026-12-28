import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.TerminalAnnuli.LayerField
/-! # Same-sequence limits of the actual integer mixed amplitudes -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- Fixed-cut amplitudes have actual limits on the original selected
sequence. Their bounded coefficient copies remain independent.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixed_integer_profiles_limits {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S)
    (sequence : ℕ → Space a) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 limit)) (A : ℝ) :
    Tendsto (fun n => layerProfiles N.left A 1
      (mixedPositiveAmplitudes S.left (C.layout (sequence n)).2.2.1)) atTop
      (𝓝 (layerProfiles N.left A 1 (mixedPositiveAmplitudes S.left (C.layout limit).2.2.1))) ∧
    Tendsto (fun n => layerProfiles N.right A 1
      (mixedPositiveAmplitudes S.right (C.layout (sequence n)).2.2.2.1)) atTop
      (𝓝 (layerProfiles N.right A 1 (mixedPositiveAmplitudes S.right (C.layout limit).2.2.2.1))) := by
  have htuple : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 (C.layout limit).2.2) := by
    simpa only [Function.comp_def,PrimitiveCertificate.withoutClocks,ContinuousLinearEquiv.apply_symm_apply]
      using (C.layout.continuous.snd.snd.tendsto limit).comp converges
  have he := ((mixedPositiveAmplitudes_continuous S.left).tendsto _).comp htuple.fst_nhds
  have hd := ((mixedPositiveAmplitudes_continuous S.right).tendsto _).comp htuple.snd_nhds.fst_nhds
  exact ⟨((layerProfiles_cont N.left continuous_const continuous_const continuous_id).tendsto _).comp he,
    ((layerProfiles_cont N.right continuous_const continuous_const continuous_id).tendsto _).comp hd⟩

end Hilbert16.RawPackets
