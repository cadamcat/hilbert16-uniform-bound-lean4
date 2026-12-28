import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CompactScalarLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedInitialStripLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripOriginal
/-! # Finite initial fast limits inside the original working-state disk -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Every fixed initial fast strip has an actual limiting flow with the
original working-state margin. A single compact finite mixed field box
contains the original strip parameters and their limit.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixed_initial_strip_trajectory {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 limit)) (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (W : ℝ) (finite : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W))
    (r : ℝ) (hr : 0 < r) (hrS : r < S.stateRadius)
    (working : ∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1, |K.solution x t-S.stateCenter| ≤ r)
    (A : ℝ) (hA : 0 < A) :
    ∃ z : ℝ → ℝ, z 0 = (C.layout limit).2.2.2.2.1-S.stateCenter ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt z (mixedFiniteField S (mixedInitialStripLimit C N A W limit,s,z s)) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, |z s| ≤ r) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Tendsto
        (fun n => K.solution (sequence n) ((A/N.clock (C.layout (sequence n)).1)*s)-S.stateCenter)
        atTop (𝓝 (z s)) := by
  let R := (r+S.stateRadius)/2
  have hrR : r < R := by dsimp [R]; linarith
  have hRS : R < S.stateRadius := by dsimp [R]; linarith
  have params := mixedInitialStripParameters_limit C N sequence admitted limit converges large W finite A
  have hW : Tendsto (fun n => (mixedStripParameters C N A true (sequence n)).2.1)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [mixedInitialStripLimit] using params.snd_nhds.fst_nhds
  obtain ⟨start,hstart⟩ := eventually_atTop.mp
    ((N.clock_large _ large).eventually (eventually_ge_atTop A) |>.and
      (hW.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))))
  let p := fun n => mixedStripParameters C N A true (sequence (n+start))
  let p₀ := mixedInitialStripLimit C N A W limit
  let B := mixedFiniteParameterBox S (A*(N.scale : ℝ)) 1 C.amplitude r C.parameterSlack
  have hp (n : ℕ) : p n ∈ B :=
    mixedStripParameters_mem C N A true hA _ (admitted _) (hstart _ (by omega)).1 1 r
      (hstart _ (by omega)).2.le (working _ (admitted _))
  have hparams : Tendsto p atTop (𝓝 p₀) := params.comp (tendsto_add_atTop_nat start)
  have hp₀ : p₀ ∈ B :=
    (mixedFiniteParameterBox_compact S _ _ _ _ _).isClosed.mem_of_tendsto hparams (Eventually.of_forall hp)
  have hi := hparams.snd_nhds.snd_nhds.snd_nhds.snd_nhds.fst_nhds.sub_const S.stateCenter
  obtain ⟨L,M,hM,hL,hb⟩ := mixedFiniteField_bounds S (A*(N.scale : ℝ)) 1 C.amplitude r C.parameterSlack R
    C.amplitude_small C.parameterSlack_small hRS
  obtain ⟨z,hz,hd,hs,hc⟩ := scalar_compact_trajectory_limit (mixedFiniteField S) B L M r R hr.le hrR
    hM hL hb p p₀ hp hp₀ hparams
    (fun n s => K.solution (sequence (n+start)) (layerStripTime A true
      (N.clock (C.layout (sequence (n+start))).1)⁻¹ s)-S.stateCenter)
    ((C.layout limit).2.2.2.2.1-S.stateCenter) (by
      simpa only [p,p₀,mixedStripParameters,mixedInitialStripLimit] using! hi)
    (fun n s hs => mixedStrip_original_derivative C N A true hA _ (admitted _) (hstart _ (by omega)).1 s hs)
    (fun n s hs => working _ (admitted _) _
      (mixedStripTime_original_mem C N A true hA _ (admitted _) (hstart _ (by omega)).1 s hs))
  refine ⟨z,hz,hd,hs,?_⟩
  intro s hs
  simpa only [layerStripTime,ite_true,div_eq_mul_inv] using
    (tendsto_add_atTop_iff_nat start).mp (hc s hs)

end Hilbert16.RawPackets
