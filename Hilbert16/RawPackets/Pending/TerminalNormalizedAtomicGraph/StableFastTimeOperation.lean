import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Algebra.Order.Field
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFastTimeIdentity
import Hilbert16.TerminalModels.StableCoordinates
/-! # Bounded analytic initial segments with small stable output -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

def stableFastTimeParameters (p : ℕ) (x : Space (p + 1 + 1)) : (ℝ × Space p) × ℝ :=
  let y := stableLayout p x
  ((y.1, y.2.2), y.2.1)

theorem stableFastTimeParameters_analytic (p : ℕ) (x : Space (p + 1 + 1)) :
    AnalyticAt ℝ (stableFastTimeParameters p) x := by
  have hL := (stableLayout p).analyticAt x
  exact ((analyticAt_fst.comp hL).prod
    ((analyticAt_snd.comp analyticAt_snd).comp hL)).prod
      ((analyticAt_fst.comp analyticAt_snd).comp hL)

def stableInverseClockArguments {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (x : Space a) : Space (S.ordinaryDimension + 1 + 1) :=
  (stableLayout S.ordinaryDimension).symm
    ((C.layout x).1⁻¹, (C.layout x).2.1, (C.layout x).2.2)

theorem stableFastTimeParameters_inverse_clock {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (x : Space a) :
    stableFastTimeParameters S.ordinaryDimension (stableInverseClockArguments C x) =
      (((C.layout x).1⁻¹, (C.layout x).2.2), (C.layout x).2.1) := by
  simp [stableFastTimeParameters, stableInverseClockArguments]

/-- The first fixed fast segment is a bounded analytic operation on the
independent inverse-clock, input and parameter coordinates. Its old-state
identity holds before imposing graph ties on those coordinates.
Source: 10-terminal.tex:890–945,973–1029; 07-regular.tex:41–45. -/
theorem stable_fixed_fast_time_operation {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (A : ℝ) (hA : 0 ≤ A)
    (v : ℝ) (η : Space S.ordinaryDimension) (hv : |v| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    ∃ op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1),
      op.center = (stableLayout S.ordinaryDimension).symm (0, v, η) ∧
      op.value op.center = v * Real.exp (-A) ∧
      ∀ x ∈ K.domain, A ≤ (C.layout x).1 →
        stableInverseClockArguments C x ∈ Metric.ball op.center op.radius →
        op.value (stableInverseClockArguments C x) = K.solution x (A / (C.layout x).1) := by
  obtain ⟨U, f, hopen, hcontains, hanalytic, href, hidentity⟩ :=
    stable_fixed_fast_time_endpoint C A hA v η hv hη
  let point := (stableLayout S.ordinaryDimension).symm (0, v, η)
  let domain := stableFastTimeParameters S.ordinaryDimension ⁻¹' U
  have hparams : Continuous (stableFastTimeParameters S.ordinaryDimension) :=
    continuous_iff_continuousAt.mpr fun x => (stableFastTimeParameters_analytic _ x).continuousAt
  have hdomain : IsOpen domain := hopen.preimage hparams
  have hpoint : point ∈ domain := by
    simpa [domain, point, stableFastTimeParameters] using hcontains
  have hvalue : AnalyticOnNhd ℝ (fun x => f (stableFastTimeParameters S.ordinaryDimension x))
      domain := fun x hx => (hanalytic _ hx).comp (stableFastTimeParameters_analytic _ x)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hdomain point hpoint
  let op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1) := {
    center := point
    radius := r / 4
    radius_positive := div_pos hr (by norm_num)
    value := fun x => f (stableFastTimeParameters S.ordinaryDimension x)
    analytic := hvalue.mono fun x hx => hball (Metric.ball_subset_ball (by linarith) hx) }
  refine ⟨op, rfl, ?_, ?_⟩
  · simpa [op, point, stableFastTimeParameters] using href
  · intro x hx hAq harg
    have hu : stableInverseClockArguments C x ∈ domain :=
      hball (Metric.ball_subset_ball (by dsimp [op] at harg ⊢; linarith) harg)
    change f (stableFastTimeParameters _ (stableInverseClockArguments C x)) = _
    rw [stableFastTimeParameters_inverse_clock]
    apply hidentity x hx hAq
    simpa only [domain, Set.mem_preimage, stableFastTimeParameters_inverse_clock] using hu

/-- On a large stable-clock sequence, one fixed fast segment has an ordinary
analytic state graph and an arbitrarily small limiting output. The choice of
its length is made once after the required target input radius is specified.
Source: 07-regular.tex:41–45,119–129; 10-terminal.tex:890–945,973–1029. -/
theorem stable_large_clock_small_initial_state {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (v : ℝ) (η : Space S.ordinaryDimension)
    (input_limit : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 v))
    (parameter_limit : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 η))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∃ op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1),
      op.center = (stableLayout S.ordinaryDimension).symm (0, v, η) ∧
      (∀ x ∈ K.domain, A ≤ (C.layout x).1 →
        stableInverseClockArguments C x ∈ Metric.ball op.center op.radius →
        op.value (stableInverseClockArguments C x) = K.solution x (A / (C.layout x).1)) ∧
      Tendsto (fun n => stableInverseClockArguments C (sequence n)) atTop (𝓝 op.center) ∧
      Tendsto (fun n => K.solution (sequence n) (A / (C.layout (sequence n)).1)) atTop
        (𝓝 (v * Real.exp (-A))) ∧
      ∀ᶠ n in atTop, A ≤ (C.layout (sequence n)).1 ∧
        stableInverseClockArguments C (sequence n) ∈ Metric.ball op.center op.radius ∧
        |K.solution (sequence n) (A / (C.layout (sequence n)).1)| < ε := by
  have hvle : |v| ≤ C.amplitude := le_of_tendsto input_limit.abs
    (Eventually.of_forall fun n => ((C.admitted _).mp (admitted n)).2.1.le)
  have hηle : ‖η - S.parameterCenter‖ ≤ C.parameterSlack :=
    le_of_tendsto (parameter_limit.sub_const _).norm
      (Eventually.of_forall fun n => ((C.admitted _).mp (admitted n)).2.2.le)
  have hdecay : Tendsto (fun A : ℝ => |v * Real.exp (-A)|) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero).abs
  obtain ⟨A, hA, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hdecay.eventually (Iio_mem_nhds hε))).exists
  obtain ⟨op, hcenter, hvalue, hidentity⟩ := stable_fixed_fast_time_operation C A hA.le v η
    (hvle.trans_lt C.amplitude_small) (hηle.trans_lt C.parameterSlack_small)
  have htuple : Tendsto (fun n => ((C.layout (sequence n)).1⁻¹,
      (C.layout (sequence n)).2.1, (C.layout (sequence n)).2.2)) atTop (𝓝 (0, v, η)) :=
    (tendsto_inv_atTop_zero.comp large).prodMk_nhds (input_limit.prodMk_nhds parameter_limit)
  have hargs : Tendsto (fun n => stableInverseClockArguments C (sequence n)) atTop
      (𝓝 op.center) := by
    rw [hcenter]
    exact ((stableLayout S.ordinaryDimension).symm.continuous.tendsto _).comp htuple
  have hargtail := hargs.eventually (Metric.ball_mem_nhds _ op.radius_positive)
  have hclocktail := large.eventually (eventually_ge_atTop A)
  have hjet : Tendsto (fun n => op.value (stableInverseClockArguments C (sequence n))) atTop
      (𝓝 (v * Real.exp (-A))) := by
    rw [← hvalue]
    exact (op.analytic _ (Metric.mem_ball_self (by linarith [op.radius_positive]))).continuousAt.tendsto.comp hargs
  have heq : (fun n => op.value (stableInverseClockArguments C (sequence n))) =ᶠ[atTop]
      (fun n => K.solution (sequence n) (A / (C.layout (sequence n)).1)) := by
    filter_upwards [hclocktail, hargtail] with n hn ha
    exact hidentity _ (admitted n) hn ha
  have hactual := hjet.congr' heq
  refine ⟨A, hA, op, hcenter, hidentity, hargs, hactual, ?_⟩
  filter_upwards [hclocktail, hargtail, hactual.abs.eventually (Iio_mem_nhds hsmall)] with n hn ha hs
  exact ⟨hn, ha, hs⟩

end Hilbert16.RawPackets
