import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionProfileLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFastTimeOperation
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.StableCoordinates
import Hilbert16.TerminalModels.StableRealField
/-! # A bounded initial action operation with arbitrarily small limiting output -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAActionFastArguments (x : Space a) :
    Space ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1) :=
  (stableLayout (S.ordinaryDimension + S.slow.count + 2)).symm
    ((additiveAActionLength C x)⁻¹, (C.layout x).2.2.2.2.1, additiveAActionSlowParameters C x)

/-- A bounded ordinary operation retains the whole original initial fast
segment. Its domain is open in all old independent arguments.
Source: 10-terminal.tex:333–347,890–945,973–1029. -/
theorem additiveA_fixed_fast_time_operation
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 0 ≤ A)
    (η : Space S.ordinaryDimension) (χ : Space S.slow.count) (δ M v : ℝ)
    (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (hv : |v| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (hprofile : ‖slowRealActionProfiles (additiveAActionReverse S)
      (fun j => (S.slow.exponent j : ℝ))
        (stableSlowArgument (slowActionParameter η χ δ M) 0 0)‖ < S.profileRadius) :
    ∃ op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1),
      op.center = (stableLayout (S.ordinaryDimension + S.slow.count + 2)).symm
        (0, v, slowActionParameter η χ δ M) ∧
      op.value op.center = v * Real.exp (-A) ∧
      ∀ x ∈ K.domain, A ≤ additiveAActionLength C x →
        additiveAActionFastArguments C x ∈ Metric.ball op.center op.radius →
        op.value (additiveAActionFastArguments C x) =
          additiveAActionState C x (A / additiveAActionLength C x) := by
  obtain ⟨U, Φ, hopen, hcontains, hanalytic, hinitial, hode, href⟩ :=
    additiveA_fixed_fast_time_flow S A hA η χ δ M v hδ hM hv hη hprofile
  let p := S.ordinaryDimension + S.slow.count + 2
  let point := (stableLayout p).symm (0, v, slowActionParameter η χ δ M)
  let domain := stableFastTimeParameters p ⁻¹' U
  have hparams : Continuous (stableFastTimeParameters p) :=
    continuous_iff_continuousAt.mpr fun x => (stableFastTimeParameters_analytic _ x).continuousAt
  have hdomain : IsOpen domain := hopen.preimage hparams
  have hpoint : point ∈ domain := by
    simpa [domain, point, stableFastTimeParameters] using hcontains
  let f := fun x => Φ (stableFastTimeParameters p x, 1)
  have hvalue : AnalyticOnNhd ℝ f domain := by
    intro x hx
    exact (hanalytic (stableFastTimeParameters p x, 1) ⟨hx, by norm_num⟩).comp
      (f := fun y => (stableFastTimeParameters p y, (1 : ℝ)))
      ((stableFastTimeParameters_analytic _ x).prod analyticAt_const)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hdomain point hpoint
  let op : BoundedAnalyticOperation (p + 1 + 1) := {
    center := point
    radius := r / 4
    radius_positive := div_pos hr (by norm_num)
    value := f
    analytic := hvalue.mono fun x hx => hball (Metric.ball_subset_ball (by linarith) hx) }
  refine ⟨op, rfl, ?_, ?_⟩
  · simpa [op, f, point, stableFastTimeParameters] using href 1 (by norm_num)
  · intro x hx hAT harg
    have hu : additiveAActionFastArguments C x ∈ domain :=
      hball (Metric.ball_subset_ball (by dsimp [op] at harg ⊢; linarith) harg)
    have hp : stableFastTimeParameters p (additiveAActionFastArguments C x) =
        (((additiveAActionLength C x)⁻¹, additiveAActionSlowParameters C x),
          (C.layout x).2.2.2.2.1) := by
      simp [stableFastTimeParameters, additiveAActionFastArguments, p]
    change Φ (stableFastTimeParameters p (additiveAActionFastArguments C x), 1) = _
    rw [hp]
    apply additiveAActionFastFlow_original_identity C working A hA U Φ hinitial hode x hx hAT
    simpa only [domain, Set.mem_preimage, hp] using hu

/-- Choose one fixed fast cut after any target input radius is specified.
The old state converges to the exact contracted input in the same ordinary
operation. Source: 10-terminal.tex:333–347,890–945,973–1029. -/
theorem additiveA_large_clock_small_initial_state
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => additiveAActionLength C (sequence n)) atTop atTop)
    (η : Space S.ordinaryDimension) (χ : Space S.slow.count) (δ M v : ℝ)
    (hδ : |δ| < 1 / 4) (hM : 0 ≤ M)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (input_limit : Tendsto (fun n => (C.layout (sequence n)).2.2.2.2.1) atTop (𝓝 v))
    (slow_limit : Tendsto (fun n => additiveAActionSlowParameters C (sequence n)) atTop
      (𝓝 (slowActionParameter η χ δ M)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∃ op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1),
      op.center = (stableLayout (S.ordinaryDimension + S.slow.count + 2)).symm
        (0, v, slowActionParameter η χ δ M) ∧
      op.value op.center = v * Real.exp (-A) ∧
      (∀ x ∈ K.domain, A ≤ additiveAActionLength C x →
        additiveAActionFastArguments C x ∈ Metric.ball op.center op.radius →
        op.value (additiveAActionFastArguments C x) =
          additiveAActionState C x (A / additiveAActionLength C x)) ∧
      Tendsto (fun n => additiveAActionFastArguments C (sequence n)) atTop (𝓝 op.center) ∧
      Tendsto (fun n => additiveAActionState C (sequence n)
        (A / additiveAActionLength C (sequence n))) atTop (𝓝 (v * Real.exp (-A))) ∧
      |v * Real.exp (-A)| < ε ∧
      ∀ᶠ n in atTop, A ≤ additiveAActionLength C (sequence n) ∧
        additiveAActionFastArguments C (sequence n) ∈ Metric.ball op.center op.radius ∧
        |additiveAActionState C (sequence n) (A / additiveAActionLength C (sequence n))| < ε := by
  have hvle : |v| ≤ C.amplitude := le_of_tendsto input_limit.abs
    (Eventually.of_forall fun n => ((C.admitted _).mp (admitted n)).2.2.2.2.1.le)
  obtain ⟨ρ, _, hρS, hprofile⟩ := additiveAAction_limiting_profile_room C working sequence admitted
    η χ δ M hδ hM slow_limit
  have hdecay : Tendsto (fun A : ℝ => |v * Real.exp (-A)|) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero).abs
  obtain ⟨A, hA, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hdecay.eventually (Iio_mem_nhds hε))).exists
  obtain ⟨op, hcenter, hvalue, hidentity⟩ := additiveA_fixed_fast_time_operation C working A hA.le
    η χ δ M v hδ hM (hvle.trans_lt (C.amplitude_small.trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))) hη
    ((hprofile 0 (by constructor <;> norm_num)).trans_lt hρS)
  have htuple := (tendsto_inv_atTop_zero.comp large).prodMk_nhds (input_limit.prodMk_nhds slow_limit)
  have hargs : Tendsto (fun n => additiveAActionFastArguments C (sequence n)) atTop (𝓝 op.center) := by
    rw [hcenter]
    exact ((stableLayout _).symm.continuous.tendsto _).comp htuple
  have hargtail := hargs.eventually (Metric.ball_mem_nhds _ op.radius_positive)
  have hclocktail := large.eventually (eventually_ge_atTop A)
  have hjet : Tendsto (fun n => op.value (additiveAActionFastArguments C (sequence n))) atTop
      (𝓝 (v * Real.exp (-A))) := by
    rw [← hvalue]
    exact (op.analytic _ (Metric.mem_ball_self (by linarith [op.radius_positive]))).continuousAt.tendsto.comp hargs
  have heq : (fun n => op.value (additiveAActionFastArguments C (sequence n))) =ᶠ[atTop]
      (fun n => additiveAActionState C (sequence n) (A / additiveAActionLength C (sequence n))) := by
    filter_upwards [hclocktail, hargtail] with n hn ha
    exact hidentity _ (admitted n) hn ha
  have hactual := hjet.congr' heq
  refine ⟨A, hA, op, hcenter, hvalue, hidentity, hargs, hactual, hsmall, ?_⟩
  filter_upwards [hclocktail, hargtail, hactual.abs.eventually (Iio_mem_nhds hsmall)] with n hn ha hs
  exact ⟨hn, ha, hs⟩

end Hilbert16.RawPackets
