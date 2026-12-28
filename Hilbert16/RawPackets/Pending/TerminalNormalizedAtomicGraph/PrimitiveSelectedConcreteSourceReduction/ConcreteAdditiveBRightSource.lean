import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CenterSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightScalars
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightSlow
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveInfiniteRatioClocks
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteSegmentKernel
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # A concrete plan on the right one-rate source

The right source is chosen before the terminal cut. Its kernel keeps the
concrete plan of the selected one-rate library.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

variable {C}

theorem InfiniteRatioCenterData.right_source_with_forwardPlan {x : ℕ → Space a}
    (D : InfiniteRatioCenterData C x) (hx : ∀ n, x n ∈ K.domain)
    (hr : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop)
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∃ (R : SegmentFieldRoom S D.reference (positiveSlow S.slow D.slowLimit) D.ordinaryLimit 0 M)
        (Q : SegmentKernel R), PrimitiveLibraryForwardPlanSources Q.library ∧ ∀ T : ℝ, 0 ≤ T →
        Tendsto (fun n => rightActionLength C (x (D.subsequence (σ n))) k T) atTop atTop ∧
        Tendsto (fun n => rightParameters C (x (D.subsequence (σ n))) k T) atTop
          (𝓝 (normalCenter S (positiveSlow S.slow D.slowLimit) D.ordinaryLimit 0 M)) := by
  let seq := fun n => x (D.subsequence n)
  have hseq : ∀ n, seq n ∈ K.domain := fun _ => hx _
  have hrseq := hr.comp D.strictMono.tendsto_atTop
  have hL : Tendsto (fun n => additiveBActionLength C (seq n)) atTop atTop :=
    (additive_infinite_ratio_clock_margins (fun n => (C.layout (seq n)).1)
      (fun n => (C.layout (seq n)).2.1) C.threshold C.threshold_large
      (fun n => ((C.admitted _).mp (hseq n)).1) hrseq).2.1
  obtain ⟨σ, hσ, M, hM, hscalar⟩ := right_scalar_subsequence C seq hseq hL k hk
  have hc : ‖positiveSlow S.slow D.slowLimit‖ < S.profileRadius :=
    (positiveSlow_norm S.slow D.slowLimit).trans_lt D.slow_small
  obtain ⟨R⟩ := segmentFieldRoom_exists S D.reference (positiveSlow S.slow D.slowLimit)
    D.ordinaryLimit 0 M D.reference_small hc D.ordinary_small (by norm_num) hM
  obtain ⟨Q, hQ⟩ := segmentKernel_with_forwardPlanSources R
  refine ⟨σ, hσ, M, hM, R, Q, hQ, ?_⟩
  intro T hT
  refine ⟨(hscalar T).1, ?_⟩
  exact rightParameters_tendsto C (fun n => seq (σ n)) (fun _ => hseq _)
    (hL.comp hσ.tendsto_atTop) (hrseq.comp hσ.tendsto_atTop)
    (D.originalSlow_converges.comp hσ.tendsto_atTop) (D.slow_converges.comp hσ.tendsto_atTop)
    (D.ordinary_converges.comp hσ.tendsto_atTop) (D.action_converges.comp hσ.tendsto_atTop)
    k (by omega) (fun T => (hscalar T).2) T hT

theorem InfiniteRatioCenterData.right_source_with_concretePlan {x : ℕ → Space a}
    (D : InfiniteRatioCenterData C x) (hx : ∀ n, x n ∈ K.domain)
    (hr : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop)
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∃ (R : SegmentFieldRoom S D.reference (positiveSlow S.slow D.slowLimit) D.ordinaryLimit 0 M)
        (Q : SegmentKernel R), PrimitiveLibraryConcretePlanSources Q.library ∧ ∀ T : ℝ, 0 ≤ T →
        Tendsto (fun n => rightActionLength C (x (D.subsequence (σ n))) k T) atTop atTop ∧
        Tendsto (fun n => rightParameters C (x (D.subsequence (σ n))) k T) atTop
          (𝓝 (normalCenter S (positiveSlow S.slow D.slowLimit) D.ordinaryLimit 0 M)) := by
  obtain ⟨σ, hσ, M, hM, R, Q, hQ, hconv⟩ := D.right_source_with_forwardPlan hx hr k hk
  exact ⟨σ, hσ, M, hM, R, Q, hQ.concretePlans, hconv⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
