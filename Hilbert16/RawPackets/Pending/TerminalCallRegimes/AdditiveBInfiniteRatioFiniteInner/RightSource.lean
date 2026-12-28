import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControlBounds
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SlowLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CenterSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightScalars
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightSlow
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveInfiniteRatioClocks
/-! # An actual right one-rate source before the terminal cut

The same original reference and limiting ordinary parameters determine a
source-backed kernel on independent arguments. Its scalar and signed slow
limits do not depend on the fixed terminal cut chosen later.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def rightParameters (x : Space a) (k : ℕ) (T : ℝ) : Space (parameterCount S) :=
  normalCenter S (rightSlow C x k T) (C.layout x).2.2.2.2.2.2.2
    (stripDelta C x (rightStart C x k))
    (rightActionLength C x k T / additiveBActionPoint C x (rightStart C x k))

theorem right_segment_parameters (x : Space a) (reference : ℝ) (k : ℕ) (T : ℝ) :
    (segmentLayout C x reference (rightStart C x k) (rightActionLength C x k T)).2.2.2.2 =
      rightParameters C x k T := rfl

theorem rightParameters_tendsto (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hL : Tendsto (fun n => additiveBActionLength C (x n)) atTop atTop)
    (hr : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop)
    {χ₀ χ₁ : Space S.slow.count} {η : Space S.ordinaryDimension} {δ M : ℝ}
    (hχ₀ : Tendsto (fun n => (C.layout (x n)).2.2.2.1) atTop (𝓝 χ₀))
    (hχ₁ : Tendsto (fun n => endpointSlow C (x n)) atTop (𝓝 χ₁))
    (hη : Tendsto (fun n => (C.layout (x n)).2.2.2.2.2.2.2) atTop (𝓝 η))
    (hδ : Tendsto (fun n => (C.layout (x n)).2.2.1) atTop (𝓝 δ))
    (k : ℕ) (hk : 0 < k)
    (hM : ∀ T : ℝ, Tendsto (fun n => rightActionLength C (x n) k T /
      additiveBActionPoint C (x n) (rightStart C (x n) k)) atTop (𝓝 M))
    (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n => rightParameters C (x n) k T) atTop
      (𝓝 (normalCenter S (positiveSlow S.slow χ₁) η 0 M)) := by
  have hd : Tendsto (fun n => stripDelta C (x n) (rightStart C (x n) k)) atTop (𝓝 (0 : ℝ)) :=
    hδ.div_atTop (right_physical_ratio_large C x hx hr k hk)
  exact normalCenter_tendsto (rightSlow_tendsto C x hx hL hr hχ₀ hχ₁ k hk T hT) hη hd (hM T)

variable {C}

/-- The actual old data select a right source and its canonical library
before every fixed terminal cut. The reference is the same middle state. -/
theorem InfiniteRatioCenterData.right_source {x : ℕ → Space a}
    (D : InfiniteRatioCenterData C x) (hx : ∀ n, x n ∈ K.domain)
    (hr : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop)
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∃ (R : SegmentFieldRoom S D.reference (positiveSlow S.slow D.slowLimit) D.ordinaryLimit 0 M)
        (Q : SegmentKernel R), ∀ T : ℝ, 0 ≤ T →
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
  obtain ⟨Q⟩ := segmentKernel_exists R
  refine ⟨σ, hσ, M, hM, R, Q, ?_⟩
  intro T hT
  refine ⟨(hscalar T).1, ?_⟩
  exact rightParameters_tendsto C (fun n => seq (σ n)) (fun _ => hseq _)
    (hL.comp hσ.tendsto_atTop) (hrseq.comp hσ.tendsto_atTop)
    (D.originalSlow_converges.comp hσ.tendsto_atTop) (D.slow_converges.comp hσ.tendsto_atTop)
    (D.ordinary_converges.comp hσ.tendsto_atTop) (D.action_converges.comp hσ.tendsto_atTop)
    k (by omega) (fun T => (hscalar T).2) T hT

end Hilbert16.RawPackets.AdditiveBActionNormalization
