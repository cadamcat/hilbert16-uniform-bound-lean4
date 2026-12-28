import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedOriginalSlowLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteStableLibrary
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
/-! # Bounded mixed length with a concrete residual plan

The slow field chooses its residual library before the fast cut. That
library keeps the concrete plan of the stable factory.
Source: 08-mixed.tex:3–39; 10-terminal.tex:973–1029,1085–1105;
07-regular.tex:41–45; 04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

theorem mixed_damped_forward_slow_source {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = true)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (L : ℝ) (hL : Tendsto (fun n => (C.layout (sequence n)).1) atTop (𝓝 L))
    (hW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop) :
    S.damped = true ∧ 0 ≤ L ∧
      Tendsto (fun n => (C.layout (sequence n)).1) atTop (𝓝 L) ∧
      Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop ∧
      ∃ b : MixedDampedSlowField S
          (mixedDampedParameter S L (C.layout limit).2.2.1 (C.layout limit).2.2.2.1
            (C.layout limit).2.2.2.2.2),
        ∃ B : StableResidualField b.spec b.spec.parameterCenter, ∃ Q : StableResidualSource B,
          PrimitiveLibraryForwardPlanSources Q.library ∧
          Tendsto (fun n => mixedDampedSlowParameters C (sequence n)) atTop
            (𝓝 b.spec.parameterCenter) ∧
          Tendsto (fun n => K.input (sequence n)) atTop (𝓝 (C.layout limit).2.2.2.2.1) ∧
          |(C.layout limit).2.2.2.2.1| < S.stateRadius ∧
          ∀ D : ℝ, Tendsto (fun n => (C.layout (sequence n)).2.1 - D) atTop atTop ∧
            Tendsto (fun n => stableResidualParameter (mixedDampedSlowParameters C (sequence n))
              (D / (C.layout (sequence n)).2.1)) atTop
                (𝓝 (stableResidualParameter b.spec.parameterCenter 0)) := by
  obtain ⟨hL0, htuple, he, hd, hη, hinput, hv⟩ :=
    mixed_damped_original_slow_limits C hdamp sequence admitted limit converges L hL
  obtain ⟨b⟩ := mixed_damped_slow_field_exists S hdamp L hL0
    (C.layout limit).2.2.1 (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2 he hd hη
  obtain ⟨B⟩ := stable_residual_field_exists b.spec b.spec.parameterCenter
    (by simpa only [sub_self, norm_zero] using b.spec.parameterRadius_positive)
  obtain ⟨Q, hQ⟩ := stable_residual_source_with_forwardPlanSources B
  refine ⟨hdamp, hL0, hL, hW, b, B, Q, hQ, htuple, hinput, hv, ?_⟩
  intro D
  have hshift : Tendsto (fun n => D / (C.layout (sequence n)).2.1) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := D)).mul (tendsto_inv_atTop_zero.comp hW)
  exact ⟨by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-D) hW,
    stableResidualParameter_tendsto htuple hshift⟩

/-- Project the concrete plan on the selected residual library. -/
theorem mixed_damped_concrete_slow_source {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = true)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (L : ℝ) (hL : Tendsto (fun n => (C.layout (sequence n)).1) atTop (𝓝 L))
    (hW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop) :
    S.damped = true ∧ 0 ≤ L ∧
      Tendsto (fun n => (C.layout (sequence n)).1) atTop (𝓝 L) ∧
      Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop ∧
      ∃ b : MixedDampedSlowField S
          (mixedDampedParameter S L (C.layout limit).2.2.1 (C.layout limit).2.2.2.1
            (C.layout limit).2.2.2.2.2),
        ∃ B : StableResidualField b.spec b.spec.parameterCenter, ∃ Q : StableResidualSource B,
          PrimitiveLibraryConcretePlanSources Q.library ∧
          Tendsto (fun n => mixedDampedSlowParameters C (sequence n)) atTop
            (𝓝 b.spec.parameterCenter) ∧
          Tendsto (fun n => K.input (sequence n)) atTop (𝓝 (C.layout limit).2.2.2.2.1) ∧
          |(C.layout limit).2.2.2.2.1| < S.stateRadius ∧
          ∀ D : ℝ, Tendsto (fun n => (C.layout (sequence n)).2.1 - D) atTop atTop ∧
            Tendsto (fun n => stableResidualParameter (mixedDampedSlowParameters C (sequence n))
              (D / (C.layout (sequence n)).2.1)) atTop
                (𝓝 (stableResidualParameter b.spec.parameterCenter 0)) := by
  obtain ⟨damped, nonnegative, finite, large, b, B, Q, forward, remainder⟩ :=
    mixed_damped_forward_slow_source C hdamp sequence admitted limit converges L hL hW
  exact ⟨damped, nonnegative, finite, large, b, B, Q, forward.concretePlans, remainder⟩

#print axioms mixed_damped_forward_slow_source

end Hilbert16.RawPackets
