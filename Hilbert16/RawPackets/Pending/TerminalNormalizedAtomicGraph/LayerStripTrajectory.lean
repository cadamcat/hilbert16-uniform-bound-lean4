import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CompactScalarLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOriginal
import Hilbert16.TerminalAnnuli.LayerField
/-! # Original working-room limits on layer endpoint strips -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

theorem layerStripOriginalParameters_mem {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (A : ℝ) (left : Bool) (hA : 0 < A)
    (x : Space a) (hx : x ∈ K.domain) (hAq : A ≤ (C.layout x).1) (r : ℝ)
    (state : ∀ t ∈ Icc (0 : ℝ) 1, |K.solution x t - S.base.stateCenter| ≤ r) :
    layerStripOriginalParameters C A left x ∈
      layerFiniteParameterBox S (1 / A) C.amplitude r C.parameterSlack := by
  have h := (C.admitted x).mp hx
  have hq := C.threshold_positive.trans h.1
  have he : ‖(C.layout x).2.1‖ ≤ C.amplitude := h.2.1.le
  have hd : ‖(C.layout x).2.2.1‖ ≤ C.amplitude := h.2.2.1.le
  have he' := (layerProfiles_norm_le S.left ((C.layout x).1 - A) 1 (C.layout x).2.1
    (sub_nonneg.mpr hAq) zero_le_one).trans he
  have hd' := (layerProfiles_norm_le S.right ((C.layout x).1 - A) 1 (C.layout x).2.2.1
    (sub_nonneg.mpr hAq) zero_le_one).trans hd
  have hz := state _ (layerStripTime_original_mem C A left hA x hx hAq 0 (by norm_num))
  change (C.layout x).1⁻¹ ∈ Icc (0 : ℝ) (1 / A) ∧ _
  refine ⟨⟨inv_nonneg.mpr hq.le, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simpa only [one_div] using! one_div_le_one_div_of_le hA hAq
  · cases left <;> simpa [layerStripOriginalParameters, layerStripParameters,
      mem_closedBall, dist_zero_right] using! (show ‖_‖ ≤ C.amplitude from by assumption)
  · cases left <;> simpa [layerStripOriginalParameters, layerStripParameters,
      mem_closedBall, dist_zero_right] using! (show ‖_‖ ≤ C.amplitude from by assumption)
  · simpa only [layerStripOriginalParameters, layerStripParameters, mem_closedBall, Real.dist_eq] using! hz
  · simpa only [layerStripOriginalParameters, layerStripParameters, mem_closedBall, dist_eq_norm] using! h.2.2.2.2.le

/-- The actual working-state bound constructs a full limiting fast-strip
trajectory and all its parameter limits on one strict subsequence. Its
inverse clock is zero; no reference solution or analytic extension is
supplied by the caller. Source: 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778. -/
theorem layer_large_clock_strip_trajectory {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (working : (PrimitiveCertificate.layer S C).WorkingRoom)
    (A : ℝ) (left : Bool) (hA : 0 < A)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ (p : LayerFiniteParameters S) (z : ℝ → ℝ),
      p.1 = 0 ∧
      Tendsto (fun n => layerStripOriginalParameters C A left (sequence (σ n))) atTop (𝓝 p) ∧
      z 0 = p.2.2.2.1 - S.base.stateCenter ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        (p, s, z s) ∈ layerStripDomain S A left ∧
          HasDerivAt z (layerStripField S A left (p, s, z s)) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, |z s| < S.base.stateBound) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Tendsto
        (fun n => K.solution (sequence (σ n))
          (layerStripTime A left (C.layout (sequence (σ n))).1⁻¹ s) - S.base.stateCenter)
        atTop (𝓝 (z s)) := by
  obtain ⟨ρ, r, hρ, hρS, hr, hrS, hworking⟩ := working
  let R := (r + S.base.stateBound) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hRS : R < S.base.stateBound := by dsimp [R]; linarith
  let B := layerFiniteParameterBox S (1 / A) C.amplitude r C.parameterSlack
  obtain ⟨N, hN⟩ := eventually_atTop.mp (large.eventually (eventually_ge_atTop A))
  let pseq := fun n => layerStripOriginalParameters C A left (sequence (n + N))
  have hp (n : ℕ) : pseq n ∈ B :=
    layerStripOriginalParameters_mem C A left hA _ (admitted _) (hN _ (by omega)) r
      (fun t ht => (hworking _ (admitted _) t ht).2.2)
  obtain ⟨p, hp₀, σ, hσ, hlimit⟩ :=
    (layerFiniteParameterBox_compact S (1 / A) C.amplitude r C.parameterSlack).tendsto_subseq hp
  let τ := fun n => σ n + N
  have hτ : StrictMono τ := fun i j hij => Nat.add_lt_add_right (hσ hij) N
  have hparams : Tendsto (fun n => layerStripOriginalParameters C A left (sequence (τ n)))
      atTop (𝓝 p) := hlimit
  have hδ : p.1 = 0 := tendsto_nhds_unique
    ((continuous_fst.tendsto p).comp hparams)
    (show Tendsto (fun n => (layerStripOriginalParameters C A left (sequence (τ n))).1)
      atTop (𝓝 (0 : ℝ)) from (tendsto_inv_atTop_zero.comp (large.comp hτ.tendsto_atTop)))
  have hinput := ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto p).comp hparams
  have hi : Tendsto (fun n => K.solution (sequence (τ n))
      (layerStripTime A left (C.layout (sequence (τ n))).1⁻¹ 0) - S.base.stateCenter)
      atTop (𝓝 (p.2.2.2.1 - S.base.stateCenter)) := hinput.sub_const _
  obtain ⟨L, M, hM, hL, hb⟩ := layerStripField_bounds S A left C.amplitude r C.parameterSlack R
    hA C.amplitude_small C.parameterSlack_small hRS
  obtain ⟨z, hz, hd, hs, hconverges⟩ := scalar_compact_trajectory_limit
    (layerStripField S A left) B L M r R hr.le hrR hM hL hb
    (fun n => layerStripOriginalParameters C A left (sequence (τ n))) p
    (fun n => hp (σ n)) hp₀ hparams
    (fun n s => K.solution (sequence (τ n))
      (layerStripTime A left (C.layout (sequence (τ n))).1⁻¹ s) - S.base.stateCenter)
    (p.2.2.2.1 - S.base.stateCenter) hi
    (fun n s hs => layerStrip_original_derivative C A left hA _ (admitted _) (hN _ (by dsimp [τ]; omega)) s hs)
    (fun n s hs => (hworking _ (admitted _) _
      (layerStripTime_original_mem C A left hA _ (admitted _) (hN _ (by dsimp [τ]; omega)) s hs)).2.2)
  refine ⟨τ, hτ, p, z, hδ, hparams, hz, ?_, fun s ht => (hs s ht).trans_lt hrS, hconverges⟩
  intro s ht
  exact ⟨layerStripBox_subset S A left C.amplitude r C.parameterSlack R hA
    C.amplitude_small C.parameterSlack_small hRS ⟨hp₀, ht, abs_le.mp ((hs s ht).trans hrR.le)⟩,
    hd s ht⟩

end Hilbert16.RawPackets
