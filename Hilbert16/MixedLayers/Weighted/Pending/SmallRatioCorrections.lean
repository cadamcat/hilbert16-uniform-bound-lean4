import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastExtraWeightBound
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioCorrections.Slots
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioCorrections.Identities
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioRegular
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmallBox
/-!
# The correction factors of the retained ratio at test inputs
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof sketch. At the band point the early slots vanish. For every remaining correction
slot, primary dominance and the side weight give an exponentially small modulus at its first
index. For its imaginary part, use real symmetry and the angular bounds on the scales together
with the background drift and the ordinary-value drift of `ChartControlledTest` on every room.
The ordinary clock corrections are real analytic and have bounded first derivatives on the fixed
smaller box. Their imaginary parts are therefore bounded by a constant times `|Im z|`.
The two-sided real rate bounds and logarithm thresholds absorb the fixed scale and rate factors
in the exponential smallness. Sum the finitely many slots. No lower bound on the angular height
is needed. Source: `08-mixed.tex:170–172,188–193,587–604`; `04-calculus.tex:46–52,128–133`. -/
/-- Both strict-small correction sums have arbitrarily small modulus and imaginary part bounded
by an arbitrarily small multiple of the angular phase, uniformly at ready chart room points.
Source: `08-mixed.tex:170–172,188–193,587–604`; `04-calculus.tex:46–52,128–133`. -/
theorem smallRatioCorrections_small {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G)
    (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m) (hlj : g.leadingNode 0 < j) (hjk : j ≤ g.ratioNode) :
    ∀ (W : PacketRequest m n k b), 2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight →
    ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (ε : ℝ), 0 < ε →
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ T : PacketTest F n b W,
          ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos)
            ((fastExtension D).restrict κ.radius κ.radius_pos).domain M pw εm T →
          ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
            ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
            (‖∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexOrdinaryPart (T.input z)) *
                ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t‖ ≤ ε ∧
              |(∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexOrdinaryPart (T.input z)) *
                ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t).im| ≤ ε * |z.im| * T.path.rate g.ratioNode z.re) ∧
            (‖∑ t, (fastPoleRatio g (fastExtension D)).denominator t (complexOrdinaryPart (T.input z)) *
                ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t‖ ≤ ε ∧
              |(∑ t, (fastPoleRatio g (fastExtension D)).denominator t (complexOrdinaryPart (T.input z)) *
                ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t).im| ≤ ε * |z.im| * T.path.rate g.ratioNode z.re) := by
  classical
  intro W hW M pw εm ε hε
  obtain ⟨H, hH, hs⟩ := RatioCorrections.corrections_small g κ.radius κ.radius_pos
    κ.ball_inside W (by linarith [smallSlopeWeight_nonneg g]) M pw εm ε hε
  refine ⟨H, hH, ?_⟩
  intro T hT sign z hz hready hCR
  have hsmall := hs T hT sign j z hjk hz hready hCR
  have heq (c : Fin 2) :
      (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t) =
      ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) 1 (by norm_num)).pointAt j.val (T.input z)).1 t := by
    apply Finset.sum_congr rfl
    intro t _
    exact RatioCorrections.small_correction_coord_eq g (fastChartData A) ν hν c j.val (T.input z) t
  constructor
  · change ‖∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
        ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t‖ ≤ ε ∧ _
    simp only [fastPoleRatio, heq]
    exact hsmall 0
  · change ‖∑ t, fastThetaCoeff g (otherMixedClock 0) ((fastSlotEquiv g).symm t).1 *
        ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t‖ ≤ ε ∧ _
    simp only [fastPoleRatio, heq]
    exact hsmall (otherMixedClock 0)

end Hilbert16.MixedLayers
