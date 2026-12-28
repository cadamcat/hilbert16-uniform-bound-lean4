import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CompactScalarLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFastParameters
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripTrajectory
/-! # Compatible fast-strip limits with a fixed original subsequence -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- A prescribed finite fast interval requires no further subsequence once
the original nonclock data have been selected. Source:
07-regular.tex:68–81; 10-terminal.tex:890–945,973–1029. -/
theorem layer_fast_strip_limit {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (p : LayerFiniteParameters S) (r : ℝ) (hr : 0 < r) (hrS : r < S.base.stateBound)
    (hp : p ∈ layerFiniteParameterBox S 0 C.amplitude r C.parameterSlack)
    (state : ∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1,
      |K.solution x t - S.base.stateCenter| ≤ r)
    (A : ℝ) (hA : 0 < A)
    (params : Tendsto (fun n => layerStripOriginalParameters C A true (sequence n)) atTop (𝓝 p)) :
    ∃ z : ℝ → ℝ, z 0 = p.2.2.2.1 - S.base.stateCenter ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt z (layerStripField S A true (p, s, z s)) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, |z s| ≤ r) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Tendsto
        (fun n => K.solution (sequence n) (A * (C.layout (sequence n)).1⁻¹ * s) - S.base.stateCenter)
        atTop (𝓝 (z s)) := by
  let R := (r + S.base.stateBound) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hRS : R < S.base.stateBound := by dsimp [R]; linarith
  let B := layerFiniteParameterBox S (1 / A) C.amplitude r C.parameterSlack
  obtain ⟨N, hN⟩ := eventually_atTop.mp (large.eventually (eventually_ge_atTop A))
  let ps := fun n => layerStripOriginalParameters C A true (sequence (n + N))
  have hps (n : ℕ) : ps n ∈ B :=
    layerStripOriginalParameters_mem C A true hA _ (admitted _) (hN _ (by omega)) r
      (state _ (admitted _))
  have hpB : p ∈ B :=
    ⟨⟨hp.1.1, hp.1.2.trans (one_div_pos.mpr hA).le⟩, hp.2⟩
  have hparams : Tendsto ps atTop (𝓝 p) := params.comp (tendsto_add_atTop_nat N)
  have hi := (((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto p).comp hparams).sub_const S.base.stateCenter
  obtain ⟨L, M, hM, hL, hb⟩ := layerStripField_bounds S A true C.amplitude r C.parameterSlack R
    hA C.amplitude_small C.parameterSlack_small hRS
  obtain ⟨z, hz, hd, hs, hconverges⟩ := scalar_compact_trajectory_limit
    (layerStripField S A true) B L M r R hr.le hrR hM hL hb ps p hps hpB hparams
    (fun n s => K.solution (sequence (n + N))
      (layerStripTime A true (C.layout (sequence (n + N))).1⁻¹ s) - S.base.stateCenter)
    (p.2.2.2.1 - S.base.stateCenter) hi
    (fun n s hs => layerStrip_original_derivative C A true hA _ (admitted _) (hN _ (by omega)) s hs)
    (fun n s hs => state _ (admitted _) _
      (layerStripTime_original_mem C A true hA _ (admitted _) (hN _ (by omega)) s hs))
  refine ⟨z, hz, hd, hs, ?_⟩
  intro s hs
  have hc := hconverges s hs
  simpa only [layerStripTime, ite_true] using
    (tendsto_add_atTop_iff_nat N).mp hc

end Hilbert16.RawPackets
