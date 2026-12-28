import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionInitialSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAResidual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.StableCoordinates
/-! # One fixed original fast cut admitted to the same residual source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

/-- Original admission and working margins construct the residual kernel
and library first, and then one fixed ordinary initial operation whose
actual original output enters that SAME source. No source or new input
admission is assumed. Source: 10-terminal.tex:333–347,890–945,973–1029. -/
theorem additiveA_action_forward_initial_source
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
              ∃ A : ℝ, 0 < A ∧
              ∃ op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1),
                op.center = (stableLayout (S.ordinaryDimension + S.slow.count + 2)).symm
                  (0, p.2.2.1, slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)) ∧
                op.value op.center = p.2.2.1 * Real.exp (-A) ∧
                (∀ x ∈ K.domain, A ≤ additiveAActionLength C x →
                  additiveAActionFastArguments C x ∈ Metric.ball op.center op.radius →
                  op.value (additiveAActionFastArguments C x) =
                    additiveAActionState C x (A / additiveAActionLength C x)) ∧
                Tendsto (fun n => additiveAActionFastArguments C (sequence (σ n))) atTop (𝓝 op.center) ∧
                Tendsto (fun n => additiveAActionLength C (sequence (σ n)) - A) atTop atTop ∧
                Tendsto (fun n => stableResidualParameter
                  (additiveAActionSlowParameters C (sequence (σ n)))
                  (A / additiveAActionLength C (sequence (σ n)))) atTop
                  (𝓝 (stableResidualParameter (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)) 0)) ∧
                Tendsto (fun n => additiveAActionState C (sequence (σ n))
                  (A / additiveAActionLength C (sequence (σ n)))) atTop (𝓝 (p.2.2.1 * Real.exp (-A))) ∧
                |p.2.2.1 * Real.exp (-A)| < Q.room.amp ∧
                ∀ᶠ n in atTop, A < additiveAActionLength C (sequence (σ n)) ∧
                  additiveAActionFastArguments C (sequence (σ n)) ∈ Metric.ball op.center op.radius ∧
                  additiveAActionResidualArguments C A (sequence (σ n)) ∈ Q.room.kernel.domain := by
  obtain ⟨σ, hσ, p, hp, htuple, b, B, Q, hQ, hslow, hall⟩ :=
    additiveA_action_forward_residual_source C working sequence admitted large ratio hratio
  have hT : Tendsto (fun n => additiveAActionLength C (sequence (σ n))) atTop atTop := by
    simpa only [sub_zero] using (hall 0).1
  have hr : 4 ≤ ratio := by
    apply ge_of_tendsto hratio
    apply Eventually.of_forall
    intro n
    apply (le_div_iff₀ (additiveAAction_admitted C (admitted n)).1).mpr
    have hQ : 4 * (C.layout (sequence n)).1 < (C.layout (sequence n)).2.1 :=
      ((C.admitted _).mp (admitted n)).2.1
    linarith only [hQ]
  have hδ : |p.1| < 1 / 4 := (abs_le.mpr hp.1).trans_lt
    ((C.amplitude_small.trans_le (min_le_right _ _)).trans_le (min_le_right _ _))
  have hη : ‖p.2.2.2 - S.parameterCenter‖ < S.parameterRadius := by
    have h := hp.2.2.2
    rw [Metric.mem_closedBall, dist_eq_norm] at h
    exact h.trans_lt C.parameterSlack_small
  have hv := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto p).comp htuple
  obtain ⟨A, hA, op, hcenter, hvalue, hidentity, hargs, hstate, hsmall, htail⟩ :=
    additiveA_large_clock_small_initial_state C working (fun n => sequence (σ n))
      (fun n => admitted (σ n)) hT p.2.2.2 p.2.1 p.1 (ratio - 1) p.2.2.1
      hδ (by linarith only [hr]) hη hv hslow (Q.room.amp / 2) (half_pos Q.room.amp_pos)
  refine ⟨σ, hσ, p, hp, htuple, b, B, Q, hQ, A, hA, op, hcenter, hvalue, hidentity, hargs,
    (hall A).1, (hall A).2, hstate, hsmall.trans (half_lt_self Q.room.amp_pos), ?_⟩
  have hp' : Tendsto (fun n => ‖stableResidualParameter
      (additiveAActionSlowParameters C (sequence (σ n))) (A / additiveAActionLength C (sequence (σ n))) -
      stableResidualParameter (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)) 0‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((hall A).2.sub_const
      (stableResidualParameter (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)) 0)).norm
  filter_upwards [htail, hT.eventually (eventually_gt_atTop A),
    (hall A).1.eventually (eventually_gt_atTop Q.room.thr),
    hp'.eventually (Iio_mem_nhds Q.room.slack_pos)] with n hn hAT hclock hparam
  refine ⟨hAT, hn.2.1, ?_⟩
  change Q.room.thr < (stableLayout _ (additiveAActionResidualArguments C A (sequence (σ n)))).1 ∧
    |(stableLayout _ (additiveAActionResidualArguments C A (sequence (σ n)))).2.1| < Q.room.amp ∧
    ‖(stableLayout _ (additiveAActionResidualArguments C A (sequence (σ n)))).2.2 -
      stableResidualParameter (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)) 0‖ < Q.room.slack
  simpa only [additiveAActionResidualArguments, ContinuousLinearEquiv.apply_symm_apply] using
    And.intro hclock (And.intro (hn.2.2.trans (half_lt_self Q.room.amp_pos)) hparam)

theorem additiveA_action_concrete_initial_source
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
              ∃ A : ℝ, 0 < A ∧
              ∃ op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1),
                op.center = (stableLayout (S.ordinaryDimension + S.slow.count + 2)).symm
                  (0, p.2.2.1, slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)) ∧
                op.value op.center = p.2.2.1 * Real.exp (-A) ∧
                (∀ x ∈ K.domain, A ≤ additiveAActionLength C x →
                  additiveAActionFastArguments C x ∈ Metric.ball op.center op.radius →
                  op.value (additiveAActionFastArguments C x) =
                    additiveAActionState C x (A / additiveAActionLength C x)) ∧
                Tendsto (fun n => additiveAActionFastArguments C (sequence (σ n))) atTop (𝓝 op.center) ∧
                Tendsto (fun n => additiveAActionLength C (sequence (σ n)) - A) atTop atTop ∧
                Tendsto (fun n => stableResidualParameter
                  (additiveAActionSlowParameters C (sequence (σ n)))
                  (A / additiveAActionLength C (sequence (σ n)))) atTop
                  (𝓝 (stableResidualParameter (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)) 0)) ∧
                Tendsto (fun n => additiveAActionState C (sequence (σ n))
                  (A / additiveAActionLength C (sequence (σ n)))) atTop (𝓝 (p.2.2.1 * Real.exp (-A))) ∧
                |p.2.2.1 * Real.exp (-A)| < Q.room.amp ∧
                ∀ᶠ n in atTop, A < additiveAActionLength C (sequence (σ n)) ∧
                  additiveAActionFastArguments C (sequence (σ n)) ∈ Metric.ball op.center op.radius ∧
                  additiveAActionResidualArguments C A (sequence (σ n)) ∈ Q.room.kernel.domain := by
  obtain ⟨σ, hσ, p, hp, htuple, b, B, Q, hQ, hrest⟩ :=
    additiveA_action_forward_initial_source C working sequence admitted large ratio hratio
  exact ⟨σ, hσ, p, hp, htuple, b, B, Q, hQ.concretePlans, hrest⟩

end Hilbert16.RawPackets
