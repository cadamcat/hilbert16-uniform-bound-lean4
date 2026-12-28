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
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- At a real point of the ordinary chart ball the ratio unit is the real cast of a real number:
the coefficient ratio times the exponential of the real background combination. -/
private lemma ratioUnit_eq_ofReal {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D) {w : Space n}
    (hw : w ∈ Metric.ball b E.radius) :
    g.ratioUnit E (complexify w) =
      (((g.leadingCoeff d / g.leadingCoeff (otherMixedClock d)) *
        Real.exp (D.background w (g.leadingNode d) -
          D.background w (g.leadingNode (otherMixedClock d)) - D.background w g.ratioNode) : ℝ) : ℂ) := by
  have hbg : ∀ l, E.background (complexify w) l = ((D.background w l : ℝ) : ℂ) :=
    fun l => E.real_agreement w hw l
  simp only [MixedUnbalancedGeometry.ratioUnit, hbg, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_exp]

/-- The strict-small correction coefficients are real casts (or zero). -/
private lemma fastThetaCoeff_im {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (c : Fin 2) (s : FastSlot m) :
    (fastThetaCoeff g c s).im = 0 := by
  have hdiv : ∀ x y : ℝ, ((x : ℂ) / (y : ℂ)).im = 0 := fun x y => by
    rw [← Complex.ofReal_div]
    exact Complex.ofReal_im _
  have hinv : ∀ y : ℝ, (((y : ℂ))⁻¹).im = 0 := fun y => by
    rw [← Complex.ofReal_inv]
    exact Complex.ofReal_im _
  cases s with
  | charge => simp [fastThetaCoeff, Complex.zero_im]
  | shift => simp [fastThetaCoeff, Complex.zero_im]
  | shiftNode l => simp [fastThetaCoeff, Complex.zero_im]
  | shiftOrdinary => simp [fastThetaCoeff, Complex.zero_im]
  | inverse => simp [fastThetaCoeff, Complex.zero_im]
  | thetaNode c' l =>
      simp only [fastThetaCoeff]
      split_ifs <;> simp [hdiv, hinv, Complex.zero_im]
  | thetaOrdinary c' =>
      simp only [fastThetaCoeff]
      split_ifs <;> simp [hdiv, hinv, Complex.zero_im]
  | leadInverse c' => simp [fastThetaCoeff, Complex.zero_im]

/-- The real ratio unit is positive and the strict-small correction coefficients are real. Source: `08-mixed.tex:120–126,615–628`. -/
theorem fastPreChart_pole_coefficients_real {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (w : Space n),
      complexify w ∈ (fastChartData A).ordinaryDomain → w ∈ Metric.ball b (fastExtension D).radius →
        ((fastPoleRatio g (fastExtension D)).unit (complexify w)).im = 0 ∧
          0 < ((fastPoleRatio g (fastExtension D)).unit (complexify w)).re ∧
            ∀ (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count),
              ((fastPoleRatio g (fastExtension D)).numerator t (complexify w)).im = 0 ∧
                ((fastPoleRatio g (fastExtension D)).denominator t (complexify w)).im = 0 := by
  intro ν hν w _ hw
  have hclock : otherMixedClock (1 : Fin 2) = 0 := by decide
  simp only [fastPoleRatio]
  refine ⟨?_, ?_, ?_⟩
  · rw [ratioUnit_eq_ofReal (g := g) (fastExtension D) hw, hclock]
    exact Complex.ofReal_im _
  · rw [ratioUnit_eq_ofReal (g := g) (fastExtension D) hw, hclock, Complex.ofReal_re]
    exact mul_pos (div_pos (g.leading_pos 1) (g.leading_pos 0)) (Real.exp_pos _)
  · intro t
    refine ⟨?_, ?_⟩
    · exact fastThetaCoeff_im g 1 ((fastSlotEquiv g).symm t).1
    · rw [hclock]
      exact fastThetaCoeff_im g 0 ((fastSlotEquiv g).symm t).1

end Hilbert16.MixedLayers
