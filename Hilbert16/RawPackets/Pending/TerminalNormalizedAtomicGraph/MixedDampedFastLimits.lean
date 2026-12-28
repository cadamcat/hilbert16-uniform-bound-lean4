import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedOriginalSlowLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
import Hilbert16.TerminalModels.StableCoordinates
/-! # Small actual post-cut inputs for bounded-length mixed damping -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

/-- Choose a single fast length after a target input radius. The actual
old post-cut states converge to the contracted limiting input, and enter
that radius on one tail. All original slow limits are used without
replacing their amplitudes by zero.
Source: 07-regular.tex:41–45,119–129; 10-terminal.tex:973–1029. -/
theorem mixed_damped_small_initial_state {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = true)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (L : ℝ) (hL : Tendsto (fun n => (C.layout (sequence n)).1) atTop (𝓝 L))
    (hW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∃ op : BoundedAnalyticOperation (mixedDampedParameterCount S + 1 + 1),
      op.center = (stableLayout (mixedDampedParameterCount S)).symm
        (0, (C.layout limit).2.2.2.2.1, mixedDampedParameter S L (C.layout limit).2.2.1
          (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2) ∧
      op.value op.center = (C.layout limit).2.2.2.2.1 * Real.exp (-D) ∧
      (∀ x ∈ K.domain, D ≤ (C.layout x).2.1 →
        mixedDampedFastArguments C x ∈ Metric.ball op.center op.radius →
        op.value (mixedDampedFastArguments C x) = K.solution x (D / (C.layout x).2.1)) ∧
      Tendsto (fun n => mixedDampedFastArguments C (sequence n)) atTop (𝓝 op.center) ∧
      Tendsto (fun n => K.solution (sequence n) (D / (C.layout (sequence n)).2.1)) atTop
        (𝓝 ((C.layout limit).2.2.2.2.1 * Real.exp (-D))) ∧
      |(C.layout limit).2.2.2.2.1 * Real.exp (-D)| < ε ∧
      ∀ᶠ n in atTop, D ≤ (C.layout (sequence n)).2.1 ∧
        mixedDampedFastArguments C (sequence n) ∈ Metric.ball op.center op.radius ∧
        |K.solution (sequence n) (D / (C.layout (sequence n)).2.1)| < ε := by
  obtain ⟨hL0, hslow, he, hd, hη, hinput, hv⟩ :=
    mixed_damped_original_slow_limits C hdamp sequence admitted limit converges L hL
  let v := (C.layout limit).2.2.2.2.1
  have hdecay : Tendsto (fun D : ℝ => |v * Real.exp (-D)|) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero).abs
  obtain ⟨D, hD, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hdecay.eventually (Iio_mem_nhds hε))).exists
  obtain ⟨op, hcenter, hvalue, hidentity⟩ := mixed_damped_fixed_fast_operation C hdamp D hD.le
    L hL0 (C.layout limit).2.2.1 (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2 v hv he hd hη
  have htuple := (tendsto_inv_atTop_zero.comp hW).prodMk_nhds (hinput.prodMk_nhds hslow)
  have hargs : Tendsto (fun n => mixedDampedFastArguments C (sequence n)) atTop (𝓝 op.center) := by
    rw [hcenter]
    exact ((stableLayout _).symm.continuous.tendsto _).comp htuple
  have hargtail := hargs.eventually (Metric.ball_mem_nhds _ op.radius_positive)
  have hclocktail := hW.eventually (eventually_ge_atTop D)
  have hjet : Tendsto (fun n => op.value (mixedDampedFastArguments C (sequence n))) atTop
      (𝓝 (v * Real.exp (-D))) := by
    rw [← hvalue]
    exact (op.analytic _ (Metric.mem_ball_self (by linarith [op.radius_positive]))).continuousAt.tendsto.comp hargs
  have heq : (fun n => op.value (mixedDampedFastArguments C (sequence n))) =ᶠ[atTop]
      (fun n => K.solution (sequence n) (D / (C.layout (sequence n)).2.1)) := by
    filter_upwards [hclocktail, hargtail] with n hn ha
    exact hidentity _ (admitted n) hn ha
  have hactual := hjet.congr' heq
  refine ⟨D, hD, op, hcenter, hvalue, hidentity, hargs, hactual, hsmall, ?_⟩
  filter_upwards [hclocktail, hargtail, hactual.abs.eventually (Iio_mem_nhds hsmall)] with n hn ha hs
  exact ⟨hn, ha, hs⟩

end Hilbert16.RawPackets
