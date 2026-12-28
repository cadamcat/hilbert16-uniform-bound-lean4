import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FastHalflineLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFastParameters
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFastStripLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOriginal
/-! # The original initial fast trajectory on the whole half-line -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

def layerFastField (S : LayerSpec) (p : LayerFiniteParameters S) (u z : ℝ) : ℝ :=
  S.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append
    (fun _ : Fin 1 => (0 : ℝ)) (layerProfiles S.left 1 u p.2.1)) 0)
    (fun _ : Fin 1 => z + S.base.stateCenter)) p.2.2.2.2)

theorem layerStripField_fast (S : LayerSpec) (p : LayerFiniteParameters S)
    (hclock : p.1 = 0) (hright : p.2.2.1 = 0) (A s z : ℝ) :
    layerStripField S A true (p, s, z) = A * layerFastField S p (A * s) z := by
  have hleft : layerProfiles S.left A s p.2.1 = layerProfiles S.left 1 (A * s) p.2.1 := by
    ext j
    simp only [layerProfiles]
    congr 2
    ring
  have hzero : layerProfiles S.right A (1 - s) 0 = 0 := by ext j; simp [layerProfiles]
  simp only [layerStripField, layerStripArgument, layerStripTime, hclock, hright,
    ite_true, mul_zero, zero_mul, zero_add, hleft, hzero, layerFastField]

/-- The actual original trajectories converge on every fixed initial fast
interval to one half-line solution. The original working-state margin holds
on the entire half-line, independently of the eventual endpoint cut.
Source: 07-regular.tex:68–81; 10-terminal.tex:890–945,973–1029. -/
theorem layer_large_clock_fast_halfline {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (working : (PrimitiveCertificate.layer S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ (p : LayerFiniteParameters S) (r : ℝ) (z : ℝ → ℝ),
      0 < r ∧ r < S.base.stateBound ∧
      p ∈ layerFiniteParameterBox S 0 C.amplitude r C.parameterSlack ∧
      p.1 = 0 ∧ p.2.2.1 = 0 ∧
      (∀ A : ℝ, Tendsto (fun n => layerStripOriginalParameters C A true (sequence (σ n)))
        atTop (𝓝 p)) ∧
      z 0 = p.2.2.2.1 - S.base.stateCenter ∧ ContinuousOn z (Ici 0) ∧
      (∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt z (layerFastField S p u (z u)) (Ici 0) u) ∧
      (∀ u ∈ Ici (0 : ℝ), |z u| ≤ r) ∧
      ∀ u ∈ Ici (0 : ℝ), Tendsto
        (fun n => K.solution (sequence (σ n)) ((C.layout (sequence (σ n))).1⁻¹ * u) - S.base.stateCenter)
        atTop (𝓝 (z u)) := by
  obtain ⟨σ, hσ, p, r, hr, hrS, hp, hclock, hright, hstate, hparams⟩ :=
    layer_large_clock_fast_parameters C working sequence admitted large
  obtain ⟨z, hcont, hd, hs, hc⟩ := scalar_fast_halfline_limit
    (fun n u => K.solution (sequence (σ n)) ((C.layout (sequence (σ n))).1⁻¹ * u) - S.base.stateCenter)
    (layerFastField S p) r (by
      intro A hA
      obtain ⟨w, hw, hwd, hws, hwc⟩ := layer_fast_strip_limit C (sequence ∘ σ)
        (fun n => admitted (σ n)) (large.comp hσ.tendsto_atTop)
        p r hr hrS hp hstate A hA (hparams A)
      refine ⟨w, ?_, hws, ?_⟩
      · intro s ht
        simpa only [layerStripField_fast S p hclock hright] using hwd s ht
      · intro s ht
        simpa only [Function.comp_def, mul_left_comm _ A, mul_assoc] using hwc s ht)
  have hi := (((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto p).comp
    (hparams 1)).sub_const S.base.stateCenter
  have hinitial : z 0 = p.2.2.2.1 - S.base.stateCenter := by
    have heq (n : ℕ) :
        K.solution (sequence (σ n)) ((C.layout (sequence (σ n))).1⁻¹ * 0) =
          (layerStripOriginalParameters C 1 true (sequence (σ n))).2.2.2.1 := by
      simp only [mul_zero, layerStripOriginalParameters, layerStripParameters, layerStripTime, ite_true]
    exact tendsto_nhds_unique (hc 0 (by simp)) (by simpa only [heq] using! hi)
  exact ⟨σ, hσ, p, r, z, hr, hrS, hp, hclock, hright, hparams, hinitial, hcont, hd, hs, hc⟩

end Hilbert16.RawPackets
