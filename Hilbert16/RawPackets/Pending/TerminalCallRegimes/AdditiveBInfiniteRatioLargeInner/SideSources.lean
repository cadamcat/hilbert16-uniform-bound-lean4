import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SideScalars
/-! # Independent source rooms for the two outer additive passages

The two ordinary slow baselines retain the original exponent signs.
The actual source kernels and libraries are chosen at their finite ratio
limits before the final endpoint strips are chosen.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint

/-- The negative-exponent part of the original limiting slow vector. -/
def negativeSlowPart (P : SlowProfileList) (χ : Space P.count) : Space P.count :=
  fun i => if P.exponent i < 0 then χ i else 0

/-- The positive-exponent part of the original limiting slow vector. -/
def positiveSlowPart (P : SlowProfileList) (χ : Space P.count) : Space P.count :=
  fun i => if P.exponent i < 0 then 0 else χ i

/-- Each signed part preserves the original strict profile margin. -/
theorem signed_slow_parts_norm_le (P : SlowProfileList) (χ : Space P.count) :
    ‖negativeSlowPart P χ‖ ≤ ‖χ‖ ∧ ‖positiveSlowPart P χ‖ ≤ ‖χ‖ := by
  constructor
  all_goals
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg χ)).mpr
    intro i
    dsimp only [negativeSlowPart, positiveSlowPart]
    split_ifs
    all_goals first | exact norm_le_pi_norm χ i | simpa only [norm_zero] using norm_nonneg χ

/-- The original field and selected strict ordinary limits construct both
actual independent one-rate source kernels before any fixed endpoint cut. -/
theorem multiplicative_side_sources (S : AdditiveBSpec) (w : ℝ)
    (χ : Space S.slow.count) (η : Space S.ordinaryDimension) (δ c : ℝ)
    (hw : |w - S.stateCenter| < S.stateRadius) (hχ : ‖χ‖ < S.profileRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (hδ : |δ| < 1 / 4) (hc : 1 < c) :
    Nonempty ((Σ R : SegmentFieldRoom S w (negativeSlowPart S.slow χ) η δ
        (c - 1 + δ * Real.log c), SegmentKernel R) ×
      (Σ R : SegmentFieldRoom S w (positiveSlowPart S.slow χ) η 0 (c - 1), SegmentKernel R)) := by
  have hn := signed_slow_parts_norm_le S.slow χ
  obtain ⟨Rl⟩ := segmentFieldRoom_exists S w (negativeSlowPart S.slow χ) η δ
    (c - 1 + δ * Real.log c) hw (hn.1.trans_lt hχ) hη hδ
      (multiplicative_left_ratio_positive δ c hδ hc).le
  obtain ⟨Ql⟩ := segmentKernel_exists Rl
  obtain ⟨Rr⟩ := segmentFieldRoom_exists S w (positiveSlowPart S.slow χ) η 0 (c - 1)
    hw (hn.2.trans_lt hχ) hη (by norm_num) (sub_pos.mpr hc).le
  obtain ⟨Qr⟩ := segmentKernel_exists Rr
  exact ⟨⟨⟨Rl, Ql⟩, ⟨Rr, Qr⟩⟩⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
