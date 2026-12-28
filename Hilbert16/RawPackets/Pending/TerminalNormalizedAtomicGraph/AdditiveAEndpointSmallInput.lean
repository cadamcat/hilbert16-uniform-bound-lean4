import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.StableCoordinates
import Hilbert16.TerminalModels.StableRealField
/-! # Small actual endpoint inputs after one fixed ordinary fast operation -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

/-- Choose one fixed fast cut after any target input radius is specified.
The old state converges to the exact contracted input in the same ordinary
operation. Source: 10-terminal.tex:333–347,890–945,973–1029. -/
theorem additiveA_endpoint_large_clock_small_initial_state
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 8 ≤ A) (right : Bool)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (large : Tendsto (fun n => additiveAEndpointActionLength C A right (sequence n)) atTop atTop)
    (η : Space S.ordinaryDimension) (χ : Space S.slow.count) (δ M v : ℝ)
    (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (hv : |v| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (input_limit : Tendsto (fun n => additiveAEndpointActionState C A right (sequence n) 0) atTop (𝓝 v))
    (slow_limit : Tendsto (fun n => additiveAEndpointSlowParameters C A right (sequence n)) atTop
      (𝓝 (slowActionParameter η χ δ M)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∃ op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1),
      op.center = (stableLayout (S.ordinaryDimension + S.slow.count + 2)).symm
        (0, v, slowActionParameter η χ δ M) ∧
      op.value op.center = v * Real.exp (-D) ∧
      (∀ x ∈ additiveAMiddleCutDomain C A, D ≤ additiveAEndpointActionLength C A right x →
        additiveAEndpointFastArguments C A right x ∈ Metric.ball op.center op.radius →
        op.value (additiveAEndpointFastArguments C A right x) =
          additiveAEndpointActionState C A right x (D / additiveAEndpointActionLength C A right x)) ∧
      Tendsto (fun n => additiveAEndpointFastArguments C A right (sequence n)) atTop (𝓝 op.center) ∧
      Tendsto (fun n => additiveAEndpointActionState C A right (sequence n)
        (D / additiveAEndpointActionLength C A right (sequence n))) atTop (𝓝 (v * Real.exp (-D))) ∧
      |v * Real.exp (-D)| < ε ∧
      ∀ᶠ n in atTop, D ≤ additiveAEndpointActionLength C A right (sequence n) ∧
        additiveAEndpointFastArguments C A right (sequence n) ∈ Metric.ball op.center op.radius ∧
        |additiveAEndpointActionState C A right (sequence n) (D / additiveAEndpointActionLength C A right (sequence n))| < ε := by
  obtain ⟨ρ, _, hρS, hprofile⟩ := additiveAEndpoint_limiting_profile_room C working A hA right
    sequence admitted (δ, χ, v, η, M) hδ hM slow_limit
  have hdecay : Tendsto (fun A : ℝ => |v * Real.exp (-A)|) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero).abs
  obtain ⟨D, hD, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hdecay.eventually (Iio_mem_nhds hε))).exists
  obtain ⟨op, hcenter, hvalue, hidentity⟩ := additiveA_endpoint_fixed_fast_time_operation C working
    A (by linarith only [hA]) right D hD.le η χ δ M v hδ hM hv hη
    ((hprofile 0 (by constructor <;> norm_num)).trans_lt hρS)
  have htuple := (tendsto_inv_atTop_zero.comp large).prodMk_nhds (input_limit.prodMk_nhds slow_limit)
  have hargs : Tendsto (fun n => additiveAEndpointFastArguments C A right (sequence n)) atTop (𝓝 op.center) := by
    rw [hcenter]
    exact ((stableLayout _).symm.continuous.tendsto _).comp htuple
  have hargtail := hargs.eventually (Metric.ball_mem_nhds _ op.radius_positive)
  have hclocktail := large.eventually (eventually_ge_atTop D)
  have hjet : Tendsto (fun n => op.value (additiveAEndpointFastArguments C A right (sequence n))) atTop
      (𝓝 (v * Real.exp (-D))) := by
    rw [← hvalue]
    exact (op.analytic _ (Metric.mem_ball_self (by linarith [op.radius_positive]))).continuousAt.tendsto.comp hargs
  have heq : (fun n => op.value (additiveAEndpointFastArguments C A right (sequence n))) =ᶠ[atTop]
      (fun n => additiveAEndpointActionState C A right (sequence n) (D / additiveAEndpointActionLength C A right (sequence n))) := by
    filter_upwards [hclocktail, hargtail] with n hn ha
    exact hidentity _ (admitted n) hn ha
  have hactual := hjet.congr' heq
  refine ⟨D, hD, op, hcenter, hvalue, hidentity, hargs, hactual, hsmall, ?_⟩
  filter_upwards [hclocktail, hargtail, hactual.abs.eventually (Iio_mem_nhds hsmall)] with n hn ha hs
  exact ⟨hn, ha, hs⟩

end Hilbert16.RawPackets
