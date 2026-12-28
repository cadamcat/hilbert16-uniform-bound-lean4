import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExponentialTailLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFastBounds
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFastHalfline
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerGrowingCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerGrowingInput
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOriginal
/-! # An actual unforced base reference from the original layer working room -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- The original admitted large-clock family constructs its unforced
reference, starting at the actual initial fast endpoint. The whole reference
keeps a strict original working-state margin. No flow defined at that input,
source library, finite cut or limiting trajectory is supplied as a premise.
Source: 07-regular.tex:68–81; 10-terminal.tex:890–945,973–1029. -/
theorem layer_large_clock_unforced_base_reference {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (working : (PrimitiveCertificate.layer S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ (p : LayerFiniteParameters S) (r : ℝ) (z b : ℝ → ℝ) (v M : ℝ),
        0 < r ∧ r < S.base.stateBound ∧
        p ∈ layerFiniteParameterBox S 0 C.amplitude r C.parameterSlack ∧
        p.1 = 0 ∧ p.2.2.1 = 0 ∧
        (∀ A : ℝ, Tendsto (fun n => layerStripOriginalParameters C A true (sequence (σ n)))
          atTop (𝓝 p)) ∧
        (∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1, |K.solution x t - S.base.stateCenter| ≤ r) ∧
        (∀ A : ℝ, 0 < A → Tendsto
          (fun n => K.solution (sequence (σ n)) (A / (C.layout (sequence (σ n))).1) - S.base.stateCenter)
          atTop (𝓝 (z A))) ∧
        Tendsto z atTop (𝓝 v) ∧ |v| ≤ r ∧ 0 ≤ M ∧
        (∀ u ∈ Ici (0 : ℝ), |z u - v| ≤ M * Real.exp (-u)) ∧
        b 0 = v ∧
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt b
          (S.base.field.realValue (Fin.append (Fin.append (fun _ : Fin 1 => s)
            (fun _ : Fin 1 => b s + S.base.stateCenter)) p.2.2.2.2)) s) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, |b s| ≤ r) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, Tendsto
          (fun n => layerMiddleOriginalTrajectory C
            (layerGrowingCut (C.layout (sequence (σ n))).1) (sequence (σ n)) s)
          atTop (𝓝 (b s)) := by
  obtain ⟨σ, hσ, p, r₁, z, hr₁, hr₁S, hp, hclock, hright, hparams, hinitial, hcont, hd, hs, hc⟩ :=
    layer_large_clock_fast_halfline C working sequence admitted large
  obtain ⟨M, hM, hbound⟩ := layerFastField_exponential_bound C p r₁ hr₁ hr₁S hp
  obtain ⟨v, hv, hvs, htail⟩ := scalar_exponential_tail_limit z
    (fun u => layerFastField S p u (z u)) M r₁ hM hd hs (fun u hu => hbound u hu (z u) (hs u hu))
  obtain ⟨ρ, r₀, hρ, hρS, hr₀, hr₀S, hworking⟩ := working
  let r := max r₁ r₀
  have hr : 0 < r := hr₁.trans_le (le_max_left _ _)
  have hrS : r < S.base.stateBound := max_lt hr₁S hr₀S
  have hstate (x : Space a) (hx : x ∈ K.domain) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |K.solution x t - S.base.stateCenter| ≤ r :=
    (hworking x hx t ht).2.2.trans (le_max_right _ _)
  have hp' : p ∈ layerFiniteParameterBox S 0 C.amplitude r C.parameterSlack :=
    ⟨hp.1, hp.2.1, hp.2.2.1,
      closedBall_subset_closedBall (le_max_left r₁ r₀) hp.2.2.2.1, hp.2.2.2.2⟩
  have hfixed (A : ℝ) (hA : 0 < A) : Tendsto
      (fun n => K.solution (sequence (σ n)) (A / (C.layout (sequence (σ n))).1) - S.base.stateCenter)
      atTop (𝓝 (z A)) := by
    simpa only [div_eq_mul_inv, mul_comm] using hc A hA.le
  have hη : Tendsto (fun n => (C.layout (sequence (σ n))).2.2.2.2) atTop (𝓝 p.2.2.2.2) := by
    have h := ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto p).comp (hparams 1)
    simpa only [layerStripOriginalParameters, layerStripParameters, Function.comp_def] using! h
  have hinput := layer_original_growing_input_limit C r hr hrS hstate (sequence ∘ σ)
    (fun n => admitted (σ n)) (large.comp hσ.tendsto_atTop) z v hfixed hv
  obtain ⟨b, hb₀, hbd, hbs, hbc⟩ := layer_growing_middle_base_trajectory C r hr hrS hstate
    (sequence ∘ σ) (fun n => admitted (σ n)) (large.comp hσ.tendsto_atTop) p.2.2.2.2 hη v hinput
  exact ⟨σ, hσ, p, r, z, b, v, M, hr, hrS, hp', hclock, hright, hparams, hstate, hfixed,
    hv, hvs.trans (le_max_left _ _), hM, htail, hb₀, hbd, hbs, hbc⟩

end Hilbert16.RawPackets
