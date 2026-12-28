import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripTrajectory
/-! # One limiting parameter tuple for all finite initial fast intervals -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

theorem layerProfiles_divergent_clock_limit (E : ChargeList) (q : ℕ → ℝ)
    (large : Tendsto q atTop atTop) (e : ℕ → Space E.count) (M : ℝ)
    (bound : ∀ n, ‖e n‖ ≤ M) :
    Tendsto (fun n => layerProfiles E (q n) 1 (e n)) atTop (𝓝 0) := by
  have decay : Tendsto (fun n => M * Real.exp (-q n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp large)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ decay
  filter_upwards [large.eventually (eventually_ge_atTop (0 : ℝ))] with n hn
  exact (layerProfiles_norm_le_exponential E (q n) (e n) hn).trans
    (mul_le_mul_of_nonneg_right (bound n) (Real.exp_nonneg _))

def layerFastParameters {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (x : Space a) : LayerFiniteParameters S :=
  (0, (C.layout x).2.1, 0, (C.layout x).2.2.2.1, (C.layout x).2.2.2.2)

/-- The original compact nonclock data are selected before any cut length.
Every finite left strip then has this same limit, with zero inverse clock
and zero right amplitude. Source: 07-regular.tex:68–81;
10-terminal.tex:890–945,973–1029. -/
theorem layer_large_clock_fast_parameters {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (working : (PrimitiveCertificate.layer S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ (p : LayerFiniteParameters S) (r : ℝ),
      0 < r ∧ r < S.base.stateBound ∧
      p ∈ layerFiniteParameterBox S 0 C.amplitude r C.parameterSlack ∧
      p.1 = 0 ∧ p.2.2.1 = 0 ∧
      (∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1, |K.solution x t - S.base.stateCenter| ≤ r) ∧
      ∀ A : ℝ, Tendsto (fun n => layerStripOriginalParameters C A true (sequence (σ n)))
        atTop (𝓝 p) := by
  obtain ⟨ρ, r, hρ, hρS, hr, hrS, hworking⟩ := working
  let B := layerFiniteParameterBox S 0 C.amplitude r C.parameterSlack
  have hp (n : ℕ) : layerFastParameters C (sequence n) ∈ B := by
    have h := (C.admitted _).mp (admitted n)
    have hi : K.solution (sequence n) 0 = (C.layout (sequence n)).2.2.2.1 :=
      (K.solution_initial _ (admitted n)).trans (C.input_identity _ (admitted n))
    refine ⟨by norm_num [layerFastParameters], ?_, ?_, ?_, ?_⟩
    · simpa [layerFastParameters, mem_closedBall, dist_zero_right] using h.2.1.le
    · simpa [layerFastParameters, mem_closedBall] using C.amplitude_positive.le
    · simpa [layerFastParameters, mem_closedBall, Real.dist_eq, hi] using
        (hworking _ (admitted n) 0 (by norm_num)).2.2
    · simpa [layerFastParameters, mem_closedBall, dist_eq_norm] using h.2.2.2.2.le
  obtain ⟨p, hp₀, σ, hσ, hlimit⟩ :=
    (layerFiniteParameterBox_compact S 0 C.amplitude r C.parameterSlack).tendsto_subseq hp
  have hzero : p.1 = 0 := le_antisymm hp₀.1.2 hp₀.1.1
  have hright : p.2.2.1 = 0 := by
    have hproj : Tendsto (fun n => (layerFastParameters C (sequence (σ n))).2.2.1)
        atTop (𝓝 p.2.2.1) :=
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto p).comp hlimit
    exact tendsto_nhds_unique hproj tendsto_const_nhds
  have he := ((continuous_fst.comp continuous_snd).tendsto p).comp hlimit
  have hv := ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto p).comp hlimit
  have hη := ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto p).comp hlimit
  refine ⟨σ, hσ, p, r, hr, hrS, hp₀, hzero, hright,
    fun x hx t ht => (hworking x hx t ht).2.2, ?_⟩
  intro A
  have hd := layerProfiles_divergent_clock_limit S.right
    (fun n => (C.layout (sequence (σ n))).1 - A)
    (tendsto_atTop_add_const_right atTop (-A) (large.comp hσ.tendsto_atTop))
    (fun n => (C.layout (sequence (σ n))).2.2.1) C.amplitude
    (fun n => ((C.admitted _).mp (admitted _)).2.2.1.le)
  have hi : ∀ n, K.solution (sequence (σ n)) (layerStripTime A true (C.layout (sequence (σ n))).1⁻¹ 0) =
      (C.layout (sequence (σ n))).2.2.2.1 := by
    intro n
    simpa [layerStripTime] using
      (K.solution_initial _ (admitted (σ n))).trans (C.input_identity _ (admitted (σ n)))
  have hδ := tendsto_inv_atTop_zero.comp (large.comp hσ.tendsto_atTop)
  have htuple := hδ.prodMk_nhds (he.prodMk_nhds (hd.prodMk_nhds (hv.prodMk_nhds hη)))
  have hp_eq : (0, p.2.1, (0 : Space S.right.count), p.2.2.2.1, p.2.2.2.2) = p := by
    simp only [← hzero, ← hright]
  rw [← hp_eq]
  simpa only [layerStripOriginalParameters, layerStripParameters, ite_true, hi,
    layerFastParameters, Function.comp_def, Prod.fst, Prod.snd, sub_eq_add_neg] using! htuple

end Hilbert16.RawPackets
