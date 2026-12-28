import Hilbert16.FlagPaths.CxAffine
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
/-! # Vertical jets of a gap comparable to its left logarithm -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.FlagPaths

/-- If the left reference logarithm is bounded by a fixed multiple of its
gap to the right reference logarithm, the individual vertical jet bounds
give a vertical jet bound measured by that gap.
Source: `02-flags.tex:366–387,419–424`. -/
theorem initialVerticalGap_jets_of_comparable {N p : ℕ} {U : Set ℝ} (openU : IsOpen U)
    {B f g fraction : ℝ} {left right : ℝ → ℂ}
    (cap : 0 ≤ B) (fractionPositive : 0 < fraction) (fractionLe : fraction ≤ 1)
    (rightOne : 1 ≤ g) (floor : 1 / fraction ≤ f - g) (comparable : fraction * f ≤ f - g)
    (leftSmooth : VSm left U) (rightSmooth : VSm right U)
    (leftJets : VJ N (B * f * plog p f) left U) (rightJets : VJ N (B * g * plog p g) right U) :
    VJ N (2 * B * (2 ^ p / fraction) * (f - g) * plog p (f - g))
      (fun v => left v - right v) U := by
  have gapPositive := (show 0 < 1 / fraction by positivity).trans_le floor
  have compare : g ≤ f := by linarith only [gapPositive]
  have leftOne := rightOne.trans compare
  have rightBound : B * g * plog p g ≤ B * f * plog p f :=
    mul_le_mul (mul_le_mul_of_nonneg_left compare cap) (plog_mono rightOne compare p)
      (plog_nonneg rightOne p) (mul_nonneg cap (zero_le_one.trans leftOne))
  have jets := leftJets.sub openU (rightJets.mono rightBound) leftSmooth rightSmooth
  have scaled := plog_scale (P := p) fractionPositive fractionLe comparable leftOne floor
  refine jets.mono ?_
  calc
    _ = (2 * B) * (f * plog p f) := by ring
    _ ≤ (2 * B) * (2 ^ p / fraction * ((f - g) * plog p (f - g))) :=
      mul_le_mul_of_nonneg_left scaled (by positivity)
    _ = _ := by ring

#print axioms initialVerticalGap_jets_of_comparable

end Hilbert16.FramePolynomial.ChartRoomAssembly
