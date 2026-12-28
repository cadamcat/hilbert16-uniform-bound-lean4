import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteStableLibrary
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.TerminalModels.ComplexActionField
/-! # Finite-ratio additive action sources with concrete plans

The residual stable library is the canonical one. Its concrete plan is
kept with the same numerical room chosen before the fast cut.
Source: 10-terminal.tex:333–347,530–555,890–945,973–1029;
11-counting.tex:724–778; 04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

/-- Original independent admission, the retained working room and the
selected finite clock ratio construct an actual source-backed residual
stable kernel. The source and its canonical library are fixed BEFORE every
fast cut; no zero-amplitude baseline or source service is assumed.
Source: 10-terminal.tex:333–347,530–555,890–945,973–1029;
11-counting.tex:724–778. -/
theorem additiveA_action_forward_residual_source
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (ratio : ℝ) (hratio : Tendsto
      (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 ratio)) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ p : ℝ × Space S.slow.count × ℝ × Space S.ordinaryDimension,
        p ∈ additiveAActionNonclockBox C ∧
        Tendsto (fun n => (C.layout (sequence (σ n))).2.2) atTop (𝓝 p) ∧
        ∃ b : AdditiveAActionStableField S (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)),
          ∃ B : StableResidualField b.spec (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)),
            ∃ Q : StableResidualSource B,
              PrimitiveLibraryForwardPlanSources Q.library ∧
              Tendsto (fun n => additiveAActionSlowParameters C (sequence (σ n))) atTop
                (𝓝 (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1))) ∧
              ∀ A : ℝ,
                Tendsto (fun n => additiveAActionLength C (sequence (σ n)) - A) atTop atTop ∧
                Tendsto (fun n => stableResidualParameter
                  (additiveAActionSlowParameters C (sequence (σ n)))
                  (A / additiveAActionLength C (sequence (σ n)))) atTop
                  (𝓝 (stableResidualParameter (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)) 0)) := by
  obtain ⟨σ, hσ, p, hp, hδ, hη, hM, htuple, hslow, hT⟩ :=
    additiveA_selected_action_parameters C sequence admitted large ratio hratio
  obtain ⟨b⟩ := additiveA_action_stable_field_exists C working (fun n => sequence (σ n))
    (fun n => admitted (σ n)) p.2.2.2 p.2.1 p.1 (ratio - 1) hδ hM hη hslow
  obtain ⟨B⟩ := stable_residual_field_exists b.spec (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1))
    (by
      change ‖slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1) -
        slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)‖ < b.radius
      simpa only [sub_self, norm_zero] using b.radius_positive)
  obtain ⟨Q, hQ⟩ := stable_residual_source_with_forwardPlanSources B
  refine ⟨σ, hσ, p, hp, htuple, b, B, Q, hQ, hslow, ?_⟩
  intro A
  have hshift : Tendsto (fun n => A / additiveAActionLength C (sequence (σ n))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := A)).mul (tendsto_inv_atTop_zero.comp hT)
  exact ⟨by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-A) hT,
    stableResidualParameter_tendsto hslow hshift⟩

theorem additiveA_action_concrete_residual_source
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (ratio : ℝ) (hratio : Tendsto
      (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 ratio)) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ p : ℝ × Space S.slow.count × ℝ × Space S.ordinaryDimension,
        p ∈ additiveAActionNonclockBox C ∧
        Tendsto (fun n => (C.layout (sequence (σ n))).2.2) atTop (𝓝 p) ∧
        ∃ b : AdditiveAActionStableField S (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)),
          ∃ B : StableResidualField b.spec (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)),
            ∃ Q : StableResidualSource B,
              PrimitiveLibraryConcretePlanSources Q.library ∧
              Tendsto (fun n => additiveAActionSlowParameters C (sequence (σ n))) atTop
                (𝓝 (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1))) ∧
              ∀ A : ℝ,
                Tendsto (fun n => additiveAActionLength C (sequence (σ n)) - A) atTop atTop ∧
                Tendsto (fun n => stableResidualParameter
                  (additiveAActionSlowParameters C (sequence (σ n)))
                  (A / additiveAActionLength C (sequence (σ n)))) atTop
                  (𝓝 (stableResidualParameter (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)) 0)) := by
  obtain ⟨σ, hσ, p, hp, htuple, b, B, Q, hQ, hrest⟩ :=
    additiveA_action_forward_residual_source C working sequence admitted large ratio hratio
  exact ⟨σ, hσ, p, hp, htuple, b, B, Q, hQ.concretePlans, hrest⟩

#print axioms additiveA_action_forward_residual_source

end Hilbert16.RawPackets
