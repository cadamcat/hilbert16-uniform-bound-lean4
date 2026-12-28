import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CompactScalarLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripOriginal
/-! # Compact limiting trajectories for both original mixed endpoint strips -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- Both fixed endpoint strips have an actual limiting finite-field
trajectory in the OLD working-state room. The selected finite mixed
parameters retain all original coefficient copies and rate faces.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_large_clock_strip_trajectory {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (A : ℝ) (left : Bool) (hA : 0 < A)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (W : ℝ) (finite : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W)) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ (p : MixedFiniteParameters S) (z : ℝ → ℝ),
      p.1 = A*(N.scale : ℝ) ∧ p.2.1 = 0 ∧
      Tendsto (fun n => mixedStripParameters C N A left (sequence (σ n))) atTop (𝓝 p) ∧
      z 0 = p.2.2.2.2.1-S.stateCenter ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (p,s,z s) ∈ mixedFiniteDomain S ∧
        HasDerivAt z (mixedFiniteField S (p,s,z s)) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, |z s| < S.stateRadius) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Tendsto
        (fun n => K.solution (sequence (σ n))
          (layerStripTime A left (N.clock (C.layout (sequence (σ n))).1)⁻¹ s)-S.stateCenter)
        atTop (𝓝 (z s)) := by
  obtain ⟨ρ,r,hρ,hρS,hr,hrS,hworking⟩ := working
  let R := (r+S.stateRadius)/2
  have hrR : r < R := by dsimp [R]; linarith
  have hRS : R < S.stateRadius := by dsimp [R]; linarith
  have hscale : Tendsto (fun n => (A/N.clock (C.layout (sequence n)).1)*(C.layout (sequence n)).2.1)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using (layer_middle_clock_and_shift_limits _ (N.clock_large _ large) A).2.mul finite
  obtain ⟨start,hstart⟩ := eventually_atTop.mp
    ((N.clock_large _ large).eventually (eventually_ge_atTop A) |>.and
      (hscale.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))))
  let B := mixedFiniteParameterBox S (A*(N.scale : ℝ)) 1 C.amplitude r C.parameterSlack
  let pseq := fun n => mixedStripParameters C N A left (sequence (n+start))
  have hp (n : ℕ) : pseq n ∈ B := mixedStripParameters_mem C N A left hA _ (admitted _)
    (hstart _ (by omega)).1 1 r (hstart _ (by omega)).2.le
    (fun t ht => (hworking _ (admitted _) t ht).2.2)
  obtain ⟨p,hp₀,σ,hσ,hlimit⟩ :=
    (mixedFiniteParameterBox_compact S (A*(N.scale : ℝ)) 1 C.amplitude r C.parameterSlack).tendsto_subseq hp
  let τ := fun n => σ n+start
  have hτ : StrictMono τ := fun i j hij => Nat.add_lt_add_right (hσ hij) start
  have hparams : Tendsto (fun n => mixedStripParameters C N A left (sequence (τ n))) atTop (𝓝 p) := hlimit
  have hL : p.1 = A*(N.scale : ℝ) := tendsto_nhds_unique hparams.fst_nhds tendsto_const_nhds
  have hW : p.2.1 = 0 := tendsto_nhds_unique hparams.snd_nhds.fst_nhds (hscale.comp hτ.tendsto_atTop)
  have hi := hparams.snd_nhds.snd_nhds.snd_nhds.snd_nhds.fst_nhds.sub_const S.stateCenter
  obtain ⟨L,M,hM,hLipschitz,hbound⟩ := mixedFiniteField_bounds S (A*(N.scale : ℝ)) 1
    C.amplitude r C.parameterSlack R C.amplitude_small C.parameterSlack_small hRS
  obtain ⟨z,hz,hd,hs,hconverges⟩ := scalar_compact_trajectory_limit
    (mixedFiniteField S) B L M r R hr.le hrR hM hLipschitz hbound
    (fun n => mixedStripParameters C N A left (sequence (τ n))) p
    (fun n => hp (σ n)) hp₀ hparams
    (fun n s => K.solution (sequence (τ n))
      (layerStripTime A left (N.clock (C.layout (sequence (τ n))).1)⁻¹ s)-S.stateCenter)
    (p.2.2.2.2.1-S.stateCenter) (by simpa only [mixedStripParameters] using! hi)
    (fun n s hs => mixedStrip_original_derivative C N A left hA _ (admitted _)
      (hstart _ (by dsimp [τ]; omega)).1 s hs)
    (fun n s hs => (hworking _ (admitted _) _
      (mixedStripTime_original_mem C N A left hA _ (admitted _) (hstart _ (by dsimp [τ]; omega)).1 s hs)).2.2)
  refine ⟨τ,hτ,p,z,hL,hW,hparams,hz,?_,fun s ht => (hs s ht).trans_lt hrS,hconverges⟩
  intro s ht
  exact ⟨mixedFiniteBox_subset S (A*(N.scale : ℝ)) 1 C.amplitude r C.parameterSlack R
    C.amplitude_small C.parameterSlack_small hRS ⟨hp₀,ht,abs_le.mp ((hs s ht).trans hrR.le)⟩,hd s ht⟩

end Hilbert16.RawPackets
