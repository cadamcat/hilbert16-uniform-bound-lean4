import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private lemma im_zero_add {z₁ z₂ : ℂ} (h₁ : z₁.im = 0) (h₂ : z₂.im = 0) : (z₁ + z₂).im = 0 := by
  simp [Complex.add_im, h₁, h₂]

private lemma im_zero_sub {z₁ z₂ : ℂ} (h₁ : z₁.im = 0) (h₂ : z₂.im = 0) : (z₁ - z₂).im = 0 := by
  simp [Complex.sub_im, h₁, h₂]

private lemma im_zero_neg {z : ℂ} (h : z.im = 0) : (-z).im = 0 := by
  simp [h]

private lemma im_zero_mul {z₁ z₂ : ℂ} (h₁ : z₁.im = 0) (h₂ : z₂.im = 0) : (z₁ * z₂).im = 0 := by
  simp [Complex.mul_im, h₁, h₂]

private lemma im_zero_exp {z : ℂ} (h : z.im = 0) : (Complex.exp z).im = 0 := by
  simp [Complex.exp_im, h]

private lemma im_zero_rat (q : ℚ) : ((q : ℂ)).im = 0 := by
  have h : (q : ℂ) = ((q : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h]
  exact Complex.ofReal_im _

private lemma im_zero_neg_mul_ofReal (r : ℝ) {z : ℂ} (h : z.im = 0) :
    ((-(r : ℂ)) * z).im = 0 := by
  rw [← Complex.ofReal_neg]
  exact im_zero_mul (Complex.ofReal_im _) h

private lemma smallSlotFactor_im_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (Y : MixedChartData A (fastExtension D)) (ν : ℝ)
    (s : FastSlot m) {w : Space n} (hw : w ∈ Metric.ball b (fastExtension D).radius) :
    ((smallSlotFactor g Y ν s) (complexify w)).im = 0 := by
  have hbg (l : Fin m) : ((fastExtension D).background (complexify w) l).im = 0 := by
    rw [(fastExtension D).real_agreement w hw l]
    exact Complex.ofReal_im _
  have hclock (c : Fin 2) : ((Y.clock c).value (complexify w)).im = 0 := by
    rw [(Y.clock c).real_agreement w hw]
    exact Complex.ofReal_im _
  cases s with
  | charge =>
      dsimp only [smallSlotFactor]
      refine im_zero_exp (im_zero_add (im_zero_sub ?_ ?_) ?_)
      · exact im_zero_mul (Complex.ofReal_im _) (hbg _)
      · exact im_zero_mul (Complex.ofReal_im _) (hclock _)
      · exact im_zero_mul (im_zero_mul (Complex.ofReal_im _) (im_zero_rat _)) (hclock _)
  | shift =>
      dsimp only [smallSlotFactor, fastSlotFactor]
      exact im_zero_exp (im_zero_neg_mul_ofReal _ (hclock _))
  | shiftNode l =>
      dsimp only [smallSlotFactor, fastSlotFactor]
      exact im_zero_mul (Complex.ofReal_im _)
        (im_zero_exp (im_zero_sub (hbg l) (im_zero_mul (Complex.ofReal_im _) (hclock _))))
  | shiftOrdinary =>
      dsimp only [smallSlotFactor, fastSlotFactor]
      exact im_zero_mul (hclock _) (im_zero_exp (im_zero_neg_mul_ofReal _ (hclock _)))
  | inverse =>
      dsimp only [smallSlotFactor, fastSlotFactor]
      exact im_zero_exp (im_zero_neg (hbg _))
  | thetaNode c l =>
      dsimp only [smallSlotFactor, fastSlotFactor]
      exact im_zero_exp (im_zero_sub (hbg l) (hbg _))
  | thetaOrdinary c =>
      dsimp only [smallSlotFactor, fastSlotFactor]
      exact im_zero_mul (hclock c) (im_zero_exp (im_zero_neg (hbg _)))
  | leadInverse c =>
      dsimp only [smallSlotFactor, fastSlotFactor]
      exact im_zero_exp (im_zero_neg (hbg _))

/-- The chosen strict-small argument factors are real on the real ordinary chart. Source: `08-mixed.tex:105–111,615–628,1144–1155`. -/
theorem smallPreChart_pole_factors_real {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν)
      (t : Fin (smallBasePres g (fastChartData A) ν hν).count) (w : Space n),
      complexify w ∈ (fastChartData A).ordinaryDomain → w ∈ Metric.ball b (fastExtension D).radius →
        ((smallBasePres g (fastChartData A) ν hν).factor t (complexify w)).im = 0 := by
  intro ν hν t w _ hw
  dsimp only [smallBasePres]
  exact smallSlotFactor_im_zero g (fastChartData A) ν ((fastSlotEquiv g).symm t).1 hw

end Hilbert16.MixedLayers
