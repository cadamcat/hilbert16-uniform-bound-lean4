import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.FlagPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The strict-small correction coefficients are real: each is a real cast, or zero on the slots of the
other clock. Source: `08-mixed.tex:105–111`. -/
private lemma fastThetaCoeff_im {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (c : Fin 2) (s : FastSlot m) :
    (fastThetaCoeff g c s).im = 0 := by
  match s with
  | .thetaNode c' l => by_cases h : c' = c <;> simp [fastThetaCoeff, h]
  | .thetaOrdinary c' => by_cases h : c' = c <;> simp [fastThetaCoeff, h]
  | .charge => simp [fastThetaCoeff]
  | .shift => simp [fastThetaCoeff]
  | .shiftNode l => simp [fastThetaCoeff]
  | .shiftOrdinary => simp [fastThetaCoeff]
  | .inverse => simp [fastThetaCoeff]
  | .leadInverse c' => simp [fastThetaCoeff]

/-- The real ratio unit is positive and the strict-small correction coefficients are real. Source: `08-mixed.tex:120–126,615–628`. -/
theorem smallPreChart_pole_coefficients_real {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (w : Space n),
      complexify w ∈ (fastChartData A).ordinaryDomain → w ∈ Metric.ball b (fastExtension D).radius →
        ((fastPoleRatio g (fastExtension D)).unit (complexify w)).im = 0 ∧
          0 < ((fastPoleRatio g (fastExtension D)).unit (complexify w)).re ∧
            ∀ (t : Fin (smallBasePres g (fastChartData A) ν hν).count),
              ((fastPoleRatio g (fastExtension D)).numerator t (complexify w)).im = 0 ∧
                ((fastPoleRatio g (fastExtension D)).denominator t (complexify w)).im = 0 := by
  intro ν hν w hdom hball
  have hbg : ∀ l : Fin m,
      (fastExtension D).background (complexify w) l = ((D.background w l : ℝ) : ℂ) :=
    fun l => (fastExtension D).real_agreement w hball l
  have hunit : (fastPoleRatio g (fastExtension D)).unit (complexify w) =
      (((g.leadingCoeff 0 / g.leadingCoeff 1) *
        Real.exp (D.background w (g.leadingNode 0) - D.background w (g.leadingNode 1) -
          D.background w g.ratioNode) : ℝ) : ℂ) := by
    show g.ratioUnit (fastExtension D) (complexify w) = _
    unfold MixedUnbalancedGeometry.ratioUnit
    have hother : otherMixedClock (0 : Fin 2) = 1 := rfl
    rw [hother]
    rw [hbg (g.leadingNode 0), hbg (g.leadingNode 1), hbg g.ratioNode]
    have hsplit : ((D.background w (g.leadingNode 0) : ℂ) -
        (D.background w (g.leadingNode 1) : ℂ) - (D.background w g.ratioNode : ℂ)) =
        ((D.background w (g.leadingNode 0) - D.background w (g.leadingNode 1) -
          D.background w g.ratioNode : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hsplit, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hunit]
    exact Complex.ofReal_im _
  · rw [hunit]
    exact mul_pos (div_pos (g.leading_pos 0) (g.leading_pos 1)) (Real.exp_pos _)
  · intro t
    refine ⟨?_, ?_⟩
    · show (fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1).im = 0
      exact fastThetaCoeff_im g 0 _
    · show (fastThetaCoeff g (otherMixedClock 0) ((fastSlotEquiv g).symm t).1).im = 0
      exact fastThetaCoeff_im g (otherMixedClock 0) _

end Hilbert16.MixedLayers
