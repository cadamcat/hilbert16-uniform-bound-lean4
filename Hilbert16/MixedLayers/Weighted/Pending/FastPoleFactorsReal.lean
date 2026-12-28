import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem complex_exp_im_zero_of_im_zero {z : ℂ} (hz : z.im = 0) :
    (Complex.exp z).im = 0 := by
  have hz' : z = (z.re : ℂ) := by
    apply Complex.ext
    · rfl
    · simp [hz]
  rw [hz', Complex.exp_ofReal_im]

/-- The chosen strict-small argument factors are real on the real ordinary chart. Source: `08-mixed.tex:105–111,615–628,1144–1155`. -/
theorem fastPreChart_pole_factors_real {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν)
      (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count) (w : Space n),
      complexify w ∈ (fastChartData A).ordinaryDomain → w ∈ Metric.ball b (fastExtension D).radius →
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor t (complexify w)).im = 0 := by
  intro ν hν t w _hordinary hball
  have hbackground (l : Fin m) :
      (fastExtension D).background (complexify w) l = (D.background w l : ℂ) :=
    (fastExtension D).real_agreement w hball l
  have hclock (c : Fin 2) :
      ((fastChartData A).clock c).value (complexify w) =
        (clockOrdinaryPart (A.clockExpression c) w : ℂ) :=
    ((fastChartData A).clock c).real_agreement w hball
  change (fastSlotFactor g (fastChartData A) (fastOmega S : ℝ) ν
    ((fastSlotEquiv g).symm t).1 (complexify w)).im = 0
  cases hs : ((fastSlotEquiv g).symm t).1 <;>
    simp [fastSlotFactor, hbackground, hclock, complex_exp_im_zero_of_im_zero]

end Hilbert16.MixedLayers
