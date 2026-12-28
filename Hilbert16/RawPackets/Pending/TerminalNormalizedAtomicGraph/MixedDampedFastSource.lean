import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFastLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalModels.StableCoordinates
/-! # Admission into the same residual source after a mixed fast cut -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

def mixedDampedResidualArguments {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (D : ℝ) (x : Space a) :
    Space ((mixedDampedParameterCount S + 1) + 1 + 1) :=
  (stableLayout (mixedDampedParameterCount S + 1)).symm
    ((C.layout x).2.1 - D, K.solution x (D / (C.layout x).2.1),
      stableResidualParameter (mixedDampedSlowParameters C x) (D / (C.layout x).2.1))

theorem mixedDampedResidualArguments_layout {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (D : ℝ) (x : Space a) :
    stableLayout (mixedDampedParameterCount S + 1) (mixedDampedResidualArguments C D x) =
      ((C.layout x).2.1 - D, K.solution x (D / (C.layout x).2.1),
        stableResidualParameter (mixedDampedSlowParameters C x) (D / (C.layout x).2.1)) :=
  (stableLayout _).apply_symm_apply _

def MixedDampedFastSourceData {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a) (L : ℝ) (limit : Space a) : Prop :=
  S.damped = true ∧ 0 ≤ L ∧
  Tendsto (fun n => (C.layout (sequence n)).1) atTop (𝓝 L) ∧
  Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop ∧
  ∃ b : MixedDampedSlowField S
      (mixedDampedParameter S L (C.layout limit).2.2.1 (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2),
    ∃ B : StableResidualField b.spec b.spec.parameterCenter, ∃ Q : StableResidualSource B,
      Tendsto (fun n => mixedDampedSlowParameters C (sequence n)) atTop (𝓝 b.spec.parameterCenter) ∧
      Tendsto (fun n => K.input (sequence n)) atTop (𝓝 (C.layout limit).2.2.2.2.1) ∧
      |(C.layout limit).2.2.2.2.1| < S.stateRadius ∧
      (∀ A : ℝ, Tendsto (fun n => (C.layout (sequence n)).2.1 - A) atTop atTop ∧
        Tendsto (fun n => stableResidualParameter (mixedDampedSlowParameters C (sequence n))
          (A / (C.layout (sequence n)).2.1)) atTop
            (𝓝 (stableResidualParameter (p := mixedDampedParameterCount S) b.spec.parameterCenter 0))) ∧
      ∃ D : ℝ, 0 < D ∧ ∃ op : BoundedAnalyticOperation (mixedDampedParameterCount S + 1 + 1),
        op.center = (stableLayout (mixedDampedParameterCount S)).symm
          (0, (C.layout limit).2.2.2.2.1, b.spec.parameterCenter) ∧
        op.value op.center = (C.layout limit).2.2.2.2.1 * Real.exp (-D) ∧
        (∀ x ∈ K.domain, D ≤ (C.layout x).2.1 →
          mixedDampedFastArguments C x ∈ Metric.ball op.center op.radius →
          op.value (mixedDampedFastArguments C x) = K.solution x (D / (C.layout x).2.1)) ∧
        Tendsto (fun n => mixedDampedFastArguments C (sequence n)) atTop (𝓝 op.center) ∧
        Tendsto (fun n => K.solution (sequence n) (D / (C.layout (sequence n)).2.1)) atTop
          (𝓝 ((C.layout limit).2.2.2.2.1 * Real.exp (-D))) ∧
        |(C.layout limit).2.2.2.2.1 * Real.exp (-D)| < Q.room.amp ∧
        (∀ᶠ n in atTop, D ≤ (C.layout (sequence n)).2.1 ∧
          mixedDampedFastArguments C (sequence n) ∈ Metric.ball op.center op.radius ∧
          mixedDampedResidualArguments C D (sequence n) ∈ Q.room.kernel.domain) ∧
        Nonempty (LargeTerminalCallRoom Q.call (fun n => mixedDampedResidualArguments C D (sequence n)))

/-- The actual mixed corner constructs its source first, then one fixed
fast operation and actual residual arguments admitted in THAT source.
Its independent clock chamber and ordinary ball use no clock/shift tie.
Source: 07-regular.tex:41–45,119–129; 10-terminal.tex:973–1029;
11-counting.tex:724–778,838–871. -/
theorem mixed_damped_original_fast_source {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = true)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (L : ℝ) (hL : Tendsto (fun n => (C.layout (sequence n)).1) atTop (𝓝 L))
    (hW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop) :
    MixedDampedFastSourceData C sequence L limit := by
  obtain ⟨_, hL0, _, _, b, B, Q, hslow, hinput, hv, hremaining⟩ :=
    mixed_damped_original_slow_source C hdamp sequence admitted limit converges L hL hW
  obtain ⟨D, hD, op, hcenter, hvalue, hidentity, hargs, hstate, hsmall, htail⟩ :=
    mixed_damped_small_initial_state C hdamp sequence admitted limit converges L hL hW
      (Q.room.amp / 2) (half_pos Q.room.amp_pos)
  have hsmall' : |(C.layout limit).2.2.2.2.1 * Real.exp (-D)| < Q.room.amp :=
    hsmall.trans (half_lt_self Q.room.amp_pos)
  have hclock := (hremaining D).1
  have hparameter := (hremaining D).2
  have hp : Tendsto (fun n => ‖stableResidualParameter (mixedDampedSlowParameters C (sequence n))
      (D / (C.layout (sequence n)).2.1) - stableResidualParameter (p := mixedDampedParameterCount S) b.spec.parameterCenter 0‖)
        atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      (hparameter.sub_const (stableResidualParameter (p := mixedDampedParameterCount S) b.spec.parameterCenter 0)).norm
  have hadmitted : ∀ᶠ n in atTop, mixedDampedResidualArguments C D (sequence n) ∈ Q.room.kernel.domain := by
    filter_upwards [htail, hclock.eventually (eventually_gt_atTop Q.room.thr),
      hp.eventually (Iio_mem_nhds Q.room.slack_pos)] with n hn hq hparam
    apply (Q.room.certificate.admitted _).mpr
    change Q.room.thr < (stableLayout _ (mixedDampedResidualArguments C D (sequence n))).1 ∧
      |(stableLayout _ (mixedDampedResidualArguments C D (sequence n))).2.1| < Q.room.amp ∧
      ‖(stableLayout _ (mixedDampedResidualArguments C D (sequence n))).2.2 -
        stableResidualParameter (p := mixedDampedParameterCount S) b.spec.parameterCenter 0‖ < Q.room.slack
    rw [mixedDampedResidualArguments_layout]
    exact ⟨hq, hn.2.2.trans (half_lt_self Q.room.amp_pos), hparam⟩
  have hroom : Nonempty (LargeTerminalCallRoom Q.call
      (fun n => mixedDampedResidualArguments C D (sequence n))) := by
    apply stable_residual_independent_room Q _ ((C.layout limit).2.2.2.2.1 * Real.exp (-D))
    · change Tendsto (fun n => (stableLayout _ (mixedDampedResidualArguments C D (sequence n))).1) _ _
      simpa only [mixedDampedResidualArguments_layout] using hclock
    · change Tendsto (fun n => (stableLayout _ (mixedDampedResidualArguments C D (sequence n))).2.1) _ _
      simpa only [mixedDampedResidualArguments_layout] using hstate
    · change Tendsto (fun n => (stableLayout _ (mixedDampedResidualArguments C D (sequence n))).2.2) _ _
      simp_rw [mixedDampedResidualArguments_layout]
      change Tendsto (fun n => stableResidualParameter (mixedDampedSlowParameters C (sequence n))
        (D / (C.layout (sequence n)).2.1)) atTop
          (𝓝 (stableResidualParameter (p := mixedDampedParameterCount S) b.spec.parameterCenter 0))
      exact hparameter
    · exact hsmall'
  refine ⟨hdamp, hL0, hL, hW, b, B, Q, hslow, hinput, hv, hremaining,
    D, hD, op, hcenter, hvalue, hidentity, hargs, hstate, hsmall', ?_, hroom⟩
  filter_upwards [htail, hadmitted] with n hn ha
  exact ⟨hn.1, hn.2.1, ha⟩

end Hilbert16.RawPackets
