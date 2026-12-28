import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionScalarField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteParameters
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
/-! # Bounded ordinary operations for the actual finite-clock endpoint pieces -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def AdditiveAEndpointFiniteControls (A : ℝ) (right : Bool) (sequence : ℕ → Space a)
    (p : AdditiveAEndpointTuple S) : Prop :=
  ∃ T : ℝ, 0 ≤ T ∧ Tendsto (fun n => additiveAEndpointActionLength C A right (sequence n)) atTop (𝓝 T) ∧
    ∃ op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1),
      op.center = Fin.cons p.2.2.1 (additiveAEndpointFiniteParameter p T) ∧
      |op.value op.center| < S.stateRadius ∧
      Tendsto (fun n => additiveAEndpointFiniteArguments C A right (sequence n)) atTop (𝓝 op.center) ∧
      (∀ x ∈ additiveAMiddleCutDomain C A,
        additiveAEndpointFiniteArguments C A right x ∈ Metric.ball op.center op.radius →
        op.value (additiveAEndpointFiniteArguments C A right x) = additiveAEndpointActionState C A right x 1) ∧
      Tendsto (fun n => additiveAEndpointActionState C A right (sequence n) 1) atTop (𝓝 (op.value op.center)) ∧
      ∀ᶠ n in atTop, sequence n ∈ additiveAEndpointFiniteOpenDomain C A right op

/-- Actual finite endpoint clocks and ORIGINAL working margins construct
one bounded ordinary operation centered at the full actual limiting
independent argument tuple. Its identity holds throughout the open common
old domain, and its actual final state retains strict original state room.
Source: 10-terminal.tex:333–347,890–945,973–1029; 11-counting.tex:724–778. -/
theorem additiveA_endpoint_finite_operation
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 8 ≤ A) (right : Bool) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (p : AdditiveAEndpointTuple S) (hδ : |p.1| < 1 / 4) (hM : 0 ≤ p.2.2.2.2)
    (hη : ‖p.2.2.2.1 - S.parameterCenter‖ < S.parameterRadius)
    (hp : Tendsto (fun n => additiveAEndpointTuple C A right (sequence n)) atTop (𝓝 p))
    (hslow : Tendsto (fun n => additiveAEndpointSlowParameters C A right (sequence n)) atTop
      (𝓝 (additiveAEndpointTupleSlow p)))
    (hinput : Tendsto (fun n => additiveAEndpointActionState C A right (sequence n) 0) atTop (𝓝 p.2.2.1))
    (T : ℝ) (hTnonnegative : 0 ≤ T)
    (hT : Tendsto (fun n => additiveAEndpointActionLength C A right (sequence n)) atTop (𝓝 T)) :
    AdditiveAEndpointFiniteControls C A right sequence p := by
  have hAone : 1 < A := by linarith only [hA]
  have hparams := additiveAEndpointFiniteParameter_tendsto C A right sequence p T hp hT
  obtain ⟨z, hz0, hder, hstate⟩ := additiveA_endpoint_finite_trajectory C working A hA right sequence admitted
    p T hδ hM hη hparams hslow hinput
  obtain ⟨V, δ, Φ, hV, hV₀, hδpos, hΦ, hinitial, hode, href⟩ :=
    Hilbert16.Flows.exists_analytic_flow_along (additiveAActionScalarDomain_open S)
      (additiveAActionScalarField_analytic S) (additiveAEndpointFiniteParameter p T) z
      (fun t ht => additiveAEndpointFiniteParameter_room C working A hA right sequence admitted p T
        hδ hM hη hslow t ht _ (hstate t ht)) hder
  have htime : Icc (0 : ℝ) 1 ⊆ Ioo (-δ) (1 + δ) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let point : Space (S.ordinaryDimension + S.slow.count + 3 + 1) := Fin.cons p.2.2.1 (additiveAEndpointFiniteParameter p T)
  let domain := additiveAActionScalarInitialParameter S ⁻¹' V
  have hopen : IsOpen domain := hV.preimage
    (continuous_iff_continuousAt.mpr fun x => (additiveAActionScalarInitialParameter_analytic S x).continuousAt)
  have hpoint : point ∈ domain := by
    simpa [domain, point, additiveAActionScalarInitialParameter, hz0] using hV₀
  let f := fun x => Φ (additiveAActionScalarInitialParameter S x, 1)
  have hf : AnalyticOnNhd ℝ f domain := by
    intro x hx
    exact (hΦ (additiveAActionScalarInitialParameter S x, 1) ⟨hx, htime (by norm_num)⟩).comp
      (f := fun y => (additiveAActionScalarInitialParameter S y, (1 : ℝ)))
      ((additiveAActionScalarInitialParameter_analytic S x).prod analyticAt_const)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen point hpoint
  let op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1) := {
    center := point
    radius := r / 4
    radius_positive := div_pos hr (by norm_num)
    value := f
    analytic := hf.mono fun x hx => hball (Metric.ball_subset_ball (by linarith) hx) }
  have hvalue : op.value op.center = z 1 := by
    simpa [op, f, point, additiveAActionScalarInitialParameter, hz0] using href 1 (by constructor <;> norm_num)
  have hargs : Tendsto (fun n => additiveAEndpointFiniteArguments C A right (sequence n)) atTop (𝓝 op.center) := by
    apply tendsto_pi_nhds.mpr
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [op, point, additiveAEndpointFiniteArguments] using hinput
    · simpa only [op, point, additiveAEndpointFiniteArguments, Fin.cons_succ] using tendsto_pi_nhds.mp hparams i
  have hid : ∀ x ∈ additiveAMiddleCutDomain C A,
      additiveAEndpointFiniteArguments C A right x ∈ Metric.ball op.center op.radius →
      op.value (additiveAEndpointFiniteArguments C A right x) = additiveAEndpointActionState C A right x 1 := by
    intro x hx harg
    have hd : additiveAEndpointFiniteArguments C A right x ∈ domain :=
      hball (Metric.ball_subset_ball (by dsimp [op] at harg ⊢; linarith) harg)
    have hdecode : additiveAActionScalarInitialParameter S (additiveAEndpointFiniteArguments C A right x) =
        (additiveAEndpointActionParameters C A right x, additiveAEndpointActionState C A right x 0) := by
      simp [additiveAActionScalarInitialParameter, additiveAEndpointFiniteArguments]
    change Φ (additiveAActionScalarInitialParameter S (additiveAEndpointFiniteArguments C A right x), 1) = _
    rw [hdecode]
    apply additiveAEndpointFiniteFlow_original_identity C A hAone right V Φ hinitial
      (fun w hw t ht => hode w hw t (htime ht)) x hx
    simpa only [domain, Set.mem_preimage, hdecode] using hd
  have htail := hargs.eventually (Metric.ball_mem_nhds _ op.radius_positive)
  have houtput : Tendsto (fun n => op.value (additiveAEndpointFiniteArguments C A right (sequence n))) atTop
      (𝓝 (op.value op.center)) :=
    (op.analytic _ (Metric.mem_ball_self (by linarith [op.radius_positive]))).continuousAt.tendsto.comp hargs
  have heq : (fun n => op.value (additiveAEndpointFiniteArguments C A right (sequence n))) =ᶠ[atTop]
      (fun n => additiveAEndpointActionState C A right (sequence n) 1) := by
    filter_upwards [htail] with n hn
    exact hid _ (admitted n) hn
  refine ⟨T, hTnonnegative, hT, op, rfl, ?_, hargs, hid, houtput.congr' heq, ?_⟩
  · rw [hvalue]
    exact hstate 1 (by constructor <;> norm_num)
  · filter_upwards [htail] with n hn
    exact ⟨admitted n, hn⟩

end Hilbert16.RawPackets
