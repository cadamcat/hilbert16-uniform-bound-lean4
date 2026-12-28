import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SideScalars
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SideSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteSegmentKernel
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Concrete plans on the two outer additive source kernels

The signed slow baselines still choose their rooms before the endpoint
strips. Each kernel keeps the concrete plan of its one-rate library.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint

theorem multiplicative_side_sources_with_forwardPlan (S : AdditiveBSpec) (w : ℝ)
    (χ : Space S.slow.count) (η : Space S.ordinaryDimension) (δ c : ℝ)
    (hw : |w - S.stateCenter| < S.stateRadius) (hχ : ‖χ‖ < S.profileRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (hδ : |δ| < 1 / 4) (hc : 1 < c) :
    ∃ (Rl : SegmentFieldRoom S w (negativeSlowPart S.slow χ) η δ
        (c - 1 + δ * Real.log c)) (Ql : SegmentKernel Rl)
      (Rr : SegmentFieldRoom S w (positiveSlowPart S.slow χ) η 0 (c - 1))
      (Qr : SegmentKernel Rr),
      PrimitiveLibraryForwardPlanSources Ql.library ∧
      PrimitiveLibraryForwardPlanSources Qr.library := by
  have hn := signed_slow_parts_norm_le S.slow χ
  obtain ⟨Rl⟩ := segmentFieldRoom_exists S w (negativeSlowPart S.slow χ) η δ
    (c - 1 + δ * Real.log c) hw (hn.1.trans_lt hχ) hη hδ
      (multiplicative_left_ratio_positive δ c hδ hc).le
  obtain ⟨Ql, hQl⟩ := segmentKernel_with_forwardPlanSources Rl
  obtain ⟨Rr⟩ := segmentFieldRoom_exists S w (positiveSlowPart S.slow χ) η 0 (c - 1)
    hw (hn.2.trans_lt hχ) hη (by norm_num) (sub_pos.mpr hc).le
  obtain ⟨Qr, hQr⟩ := segmentKernel_with_forwardPlanSources Rr
  exact ⟨Rl, Ql, Rr, Qr, hQl, hQr⟩

theorem multiplicative_side_sources_with_concretePlan (S : AdditiveBSpec) (w : ℝ)
    (χ : Space S.slow.count) (η : Space S.ordinaryDimension) (δ c : ℝ)
    (hw : |w - S.stateCenter| < S.stateRadius) (hχ : ‖χ‖ < S.profileRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (hδ : |δ| < 1 / 4) (hc : 1 < c) :
    ∃ (Rl : SegmentFieldRoom S w (negativeSlowPart S.slow χ) η δ
        (c - 1 + δ * Real.log c)) (Ql : SegmentKernel Rl)
      (Rr : SegmentFieldRoom S w (positiveSlowPart S.slow χ) η 0 (c - 1))
      (Qr : SegmentKernel Rr),
      PrimitiveLibraryConcretePlanSources Ql.library ∧
      PrimitiveLibraryConcretePlanSources Qr.library := by
  obtain ⟨Rl, Ql, Rr, Qr, hQl, hQr⟩ :=
    multiplicative_side_sources_with_forwardPlan S w χ η δ c hw hχ hη hδ hc
  exact ⟨Rl, Ql, Rr, Qr, hQl.concretePlans, hQr.concretePlans⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
