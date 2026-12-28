import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryActualNormalization
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryShiftedRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
/-! # Actual bounded shifted-clock coefficients and independent source fields -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} (D : MixedBoundaryClockData C sequence)

namespace MixedBoundaryClockData

def parameters (x : Space a) : Space (mixedBoundedWParameterCount D.spec) :=
  mixedBoundedWParameter D.spec (D.arguments x).2.1 (C.layout x).2.2.1
    (C.layout x).2.2.2.1 (C.layout x).2.2.2.2.2

theorem bounded_rates : MixedBoundedWRateData D.spec := by
  refine ⟨D.left,D.right,?_,?_⟩
  · intro j hj
    have h := (half_pos S.fastLower_positive).trans_le (D.fast_left j hj)
    exact_mod_cast h
  · intro j hj
    have h := (half_pos S.fastLower_positive).trans_le (D.fast_right j hj)
    exact_mod_cast h

/-- The transformed bounded clock and all original independent coefficient
copies converge together. Their limiting amplitudes and input retain the
strict original analytic room. Source: 10-terminal.tex:973–1029. -/
theorem finite_coefficients (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (W : ℝ) (finite : Tendsto (fun n => (D.arguments (sequence (D.subsequence n))).2.1) atTop (𝓝 W)) :
    0 ≤ W ∧
    Tendsto (fun n => D.parameters (sequence (D.subsequence n))) atTop
      (𝓝 (mixedBoundedWParameter D.spec W (C.layout limit).2.2.1
        (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2)) ∧
    ‖(C.layout limit).2.2.1‖ < D.spec.profileRadius ∧
    ‖(C.layout limit).2.2.2.1‖ < D.spec.profileRadius ∧
    ‖(C.layout limit).2.2.2.2.2-S.parameterCenter‖ < D.spec.parameterRadius ∧
    |(C.layout limit).2.2.2.2.1-S.stateCenter| < D.spec.stateRadius := by
  have htuple : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 (C.layout limit).2.2) := by
    simpa only [Function.comp_def,PrimitiveCertificate.withoutClocks,ContinuousLinearEquiv.apply_symm_apply]
      using (C.layout.continuous.snd.snd.tendsto limit).comp converges
  have he := htuple.fst_nhds
  have hd := htuple.snd_nhds.fst_nhds
  have hz := htuple.snd_nhds.snd_nhds.fst_nhds
  have hη := htuple.snd_nhds.snd_nhds.snd_nhds
  have hb (n : ℕ) := (C.admitted _).mp (admitted n)
  refine ⟨ge_of_tendsto finite (Eventually.of_forall fun n => (D.arguments_positive (admitted _)).2.le),?_,
    (le_of_tendsto he.norm (Eventually.of_forall fun n => (hb n).2.2.2.2.2.2.2.1.le)).trans_lt C.amplitude_small,
    (le_of_tendsto hd.norm (Eventually.of_forall fun n => (hb n).2.2.2.2.2.2.2.2.1.le)).trans_lt C.amplitude_small,
    (le_of_tendsto (hη.sub_const _).norm (Eventually.of_forall fun n => (hb n).2.2.2.2.2.2.2.2.2.2.le)).trans_lt C.parameterSlack_small,
    (le_of_tendsto (hz.sub_const _).abs (Eventually.of_forall fun n => (hb n).2.2.2.2.2.2.2.2.2.1.le)).trans_lt C.inputRadius_small⟩
  have hs := D.strictMono.tendsto_atTop
  change Tendsto (fun n => mixedBoundedWParameter S (D.arguments (sequence (D.subsequence n))).2.1
    (C.layout (sequence (D.subsequence n))).2.2.1 (C.layout (sequence (D.subsequence n))).2.2.2.1
    (C.layout (sequence (D.subsequence n))).2.2.2.2.2) atTop
    (𝓝 (mixedBoundedWParameter S W (C.layout limit).2.2.1 (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2))
  apply tendsto_pi_nhds.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [parameters,mixedBoundedWParameter,Fin.append_left] using finite
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [parameters,mixedBoundedWParameter,Fin.append_left,Fin.append_right]
          using! (tendsto_pi_nhds.mp he j).comp hs
      · simpa only [parameters,mixedBoundedWParameter,Fin.append_left,Fin.append_right]
          using! (tendsto_pi_nhds.mp hd j).comp hs
    · simpa only [parameters,mixedBoundedWParameter,Fin.append_right]
        using! (tendsto_pi_nhds.mp hη j).comp hs

/-- Any already constructed old interior state center gives the full
independent bounded-clock source field, with the same shifted-clock and
coefficient limits. Source: 10-terminal.tex:846–889,973–1029. -/
theorem finite_field_room (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (W : ℝ) (finite : Tendsto (fun n => (D.arguments (sequence (D.subsequence n))).2.1) atTop (𝓝 W))
    (v : ℝ) (hv : |v-S.stateCenter| < S.stateRadius) :
    Nonempty (MixedBoundedWFieldRoom D.spec v (mixedBoundedWParameter D.spec W
      (C.layout limit).2.2.1 (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2)) := by
  obtain ⟨hW,_,he,hd,hη,_⟩ := D.finite_coefficients admitted limit converges W finite
  exact mixed_bounded_W_field_room_exists D.spec D.bounded_rates v W hW _ _ _ he hd hη hv

end MixedBoundaryClockData
end Hilbert16.RawPackets
