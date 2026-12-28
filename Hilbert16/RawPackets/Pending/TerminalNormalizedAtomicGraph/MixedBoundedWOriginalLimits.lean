import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
/-! # Original bounded-clock mixed coefficient limits -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def mixedBoundedWParameters {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) : Space (mixedBoundedWParameterCount S) :=
  mixedBoundedWParameter S (C.layout x).2.1 (C.layout x).2.2.1
    (C.layout x).2.2.2.1 (C.layout x).2.2.2.2.2

/-- Actual original nonclock limits retain their strict larger-box room.
The finite second clock is inserted separately, instead of being read
from its erased coordinate in the nonclock tuple.
Source: 08-mixed.tex:3–39; 10-terminal.tex:973–1029,1085–1105. -/
theorem mixed_bounded_W_original_limits {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (W : ℝ) (finite : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W)) :
    0 ≤ W ∧
    Tendsto (fun n => mixedBoundedWParameters C (sequence n)) atTop
      (𝓝 (mixedBoundedWParameter S W (C.layout limit).2.2.1 (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2)) ∧
    ‖(C.layout limit).2.2.1‖ < S.profileRadius ∧ ‖(C.layout limit).2.2.2.1‖ < S.profileRadius ∧
    ‖(C.layout limit).2.2.2.2.2 - S.parameterCenter‖ < S.parameterRadius ∧
    Tendsto (fun n => K.input (sequence n)) atTop (𝓝 (C.layout limit).2.2.2.2.1) ∧
    |(C.layout limit).2.2.2.2.1 - S.stateCenter| < S.stateRadius := by
  have htuple : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 (C.layout limit).2.2) := by
    simpa only [Function.comp_def, PrimitiveCertificate.withoutClocks, ContinuousLinearEquiv.apply_symm_apply]
      using (C.layout.continuous.snd.snd.tendsto limit).comp converges
  have he := htuple.fst_nhds
  have hd := htuple.snd_nhds.fst_nhds
  have hz := htuple.snd_nhds.snd_nhds.fst_nhds
  have hη := htuple.snd_nhds.snd_nhds.snd_nhds
  have hbounds (n : ℕ) : 0 ≤ (C.layout (sequence n)).2.1 ∧
      ‖(C.layout (sequence n)).2.2.1‖ ≤ C.amplitude ∧
      ‖(C.layout (sequence n)).2.2.2.1‖ ≤ C.amplitude ∧
      |(C.layout (sequence n)).2.2.2.2.1 - S.stateCenter| ≤ C.inputRadius ∧
      ‖(C.layout (sequence n)).2.2.2.2.2 - S.parameterCenter‖ ≤ C.parameterSlack := by
    obtain ⟨_, hW, _, _, _, _, _, he, hd, hz, hη⟩ := (C.admitted _).mp (admitted n)
    exact ⟨hW.le, he.le, hd.le, hz.le, hη.le⟩
  refine ⟨ge_of_tendsto finite (Eventually.of_forall fun n => (hbounds n).1), ?_,
    (le_of_tendsto he.norm (Eventually.of_forall fun n => (hbounds n).2.1)).trans_lt C.amplitude_small,
    (le_of_tendsto hd.norm (Eventually.of_forall fun n => (hbounds n).2.2.1)).trans_lt C.amplitude_small,
    (le_of_tendsto (hη.sub_const _).norm (Eventually.of_forall fun n => (hbounds n).2.2.2.2)).trans_lt C.parameterSlack_small,
    hz.congr' (Eventually.of_forall fun n => (C.input_identity _ (admitted n)).symm),
    (le_of_tendsto (hz.sub_const _).abs (Eventually.of_forall fun n => (hbounds n).2.2.2.1)).trans_lt C.inputRadius_small⟩
  apply tendsto_pi_nhds.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [mixedBoundedWParameters, mixedBoundedWParameter, Fin.append_left] using finite
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [mixedBoundedWParameters, mixedBoundedWParameter, Fin.append_left, Fin.append_right] using tendsto_pi_nhds.mp he j
      · simpa only [mixedBoundedWParameters, mixedBoundedWParameter, Fin.append_left, Fin.append_right] using tendsto_pi_nhds.mp hd j
    · simpa only [mixedBoundedWParameters, mixedBoundedWParameter, Fin.append_right] using tendsto_pi_nhds.mp hη j

end Hilbert16.RawPackets
