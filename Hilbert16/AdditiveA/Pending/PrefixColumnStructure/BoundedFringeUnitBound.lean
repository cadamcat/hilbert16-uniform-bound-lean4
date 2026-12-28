import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Bounds for bounded-clock fringe unit prefactors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The closed ball of radius `3/2` times the ordinary radius lies in the geometric ordinary
domain, the ball of radius `2` times the ordinary radius. -/
private theorem closedBall_three_half_subset_geomOrdDomain (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
      additiveGeomOrdDomain X G := by
  intro w hw
  have hr := additiveOrdRadius_pos X G
  rw [Metric.mem_closedBall] at hw
  unfold additiveGeomOrdDomain
  rw [Metric.mem_ball]
  linarith

/-- The ordinary inner clock is continuous on the closed ball of radius `3/2` times the
ordinary radius. -/
private theorem continuousOn_chartClock0Ord_closedBall (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    ContinuousOn (chartClock0Ord G)
      (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) := by
  intro w hw
  have htarget := additiveGeomOrdDomain_subset_target X G
    (closedBall_three_half_subset_geomOrdDomain X G hw)
  exact (analyticAt_chartClock0Ord G htarget.1.1.1.1.2).continuousAt.continuousWithinAt

/-- Each holomorphic background is continuous on the closed ball of radius `3/2` times the
ordinary radius. -/
private theorem continuousOn_background_closedBall (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (i : Fin m) :
    ContinuousOn (fun w => (additiveChartExtension G).background w i)
      (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) := by
  intro w hw
  have htarget := additiveGeomOrdDomain_subset_target X G
    (closedBall_three_half_subset_geomOrdDomain X G hw)
  exact ((additiveChartExtension G).background_analytic i w
    htarget.1.1.1.1.1).continuousAt.continuousWithinAt

/-- Express the prefactor as a function of the outer correction and ordinary
point on the compact product of `closedBall 0 (3/32)` and the ordinary
closed ball of radius `3/2 * additiveOrdRadius X G`. The latter lies in
`additiveGeomOrdDomain X G`; `ordinary_clock0_mem_innerRoom_on_geomOrd`
puts the ordinary inner clock in the slit plane. Thus its fixed complex
powers and logarithm, the backgrounds, and the unit power are continuous
on the compact product. Take a nonnegative compact norm bound and
substitute the actual correction and ordinary point.
Source: `06-additive.tex:1209–1252,1385–1450`. -/
theorem exists_boundedFringePrefactorUnit_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hv : G.clockExpression 0 = .ordinary v)
    (π : ℤ × ℤ × ℕ × ℕ) (vExp : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ y ∈ additiveGeomMidRoom hmodel X G,
        ‖boundedFringePrefactorUnit hmodel X G π vExp y‖ ≤ M := by
  let gfun : ℂ × ComplexSpace n → ℂ := fun p =>
    chargePower X.denominator π.1 (chartClock0Ord G p.2) *
      Complex.log (chartClock0Ord G p.2) ^ π.2.2.1 *
      unitPower ((π.2.1 : ℝ) / (X.denominator : ℝ)) p.1 *
      ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
        (additiveChartExtension G).background p.2 (additiveOuterLeadNode hmodel G) +
        Complex.log (1 + p.1)) ^ vExp
  let Kc : Set (ℂ × ComplexSpace n) :=
    Metric.closedBall (0 : ℂ) (3 / 32) ×ˢ
      Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)
  have hKc : IsCompact Kc :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hslit : ∀ p ∈ Kc, chartClock0Ord G p.2 ∈ Complex.slitPlane := fun p hp =>
    (ordinary_clock0_mem_innerRoom_on_geomOrd X G hv true
      (closedBall_three_half_subset_geomOrdDomain X G hp.2)).2
  have hone : ∀ p ∈ Kc, 1 + p.1 ∈ Complex.slitPlane := by
    intro p hp
    have hn : ‖p.1‖ ≤ 3 / 32 := by
      have h := hp.1
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hre : |p.1.re| ≤ 3 / 32 := (Complex.abs_re_le_norm p.1).trans hn
    rw [Complex.mem_slitPlane_iff, Complex.add_re, Complex.one_re]
    left
    linarith [(abs_le.mp hre).1]
  have hz : ContinuousOn (fun p : ℂ × ComplexSpace n => chartClock0Ord G p.2) Kc :=
    (continuousOn_chartClock0Ord_closedBall X G).comp continuous_snd.continuousOn
      (fun p hp => hp.2)
  have hbg : ContinuousOn (fun p : ℂ × ComplexSpace n =>
      (additiveChartExtension G).background p.2 (additiveOuterLeadNode hmodel G)) Kc :=
    (continuousOn_background_closedBall X G (additiveOuterLeadNode hmodel G)).comp
      continuous_snd.continuousOn (fun p hp => hp.2)
  have hpow1 : ContinuousOn (fun p : ℂ × ComplexSpace n =>
      chartClock0Ord G p.2 ^ ((π.1 : ℂ) / (X.denominator : ℂ))) Kc :=
    hz.cpow_const hslit
  have hlog : ContinuousOn (fun p : ℂ × ComplexSpace n =>
      Complex.log (chartClock0Ord G p.2)) Kc :=
    hz.clog hslit
  have hpow2 : ContinuousOn (fun p : ℂ × ComplexSpace n =>
      Complex.log (chartClock0Ord G p.2) ^ π.2.2.1) Kc :=
    hlog.pow _
  have hlog1 : ContinuousOn (fun p : ℂ × ComplexSpace n => Complex.log (1 + p.1)) Kc :=
    (continuousOn_const.add continuousOn_fst).clog hone
  have hexp : ContinuousOn (fun p : ℂ × ComplexSpace n =>
      unitPower ((π.2.1 : ℝ) / (X.denominator : ℝ)) p.1) Kc := by
    have h : ContinuousOn (fun p : ℂ × ComplexSpace n =>
        ((((π.2.1 : ℝ) / (X.denominator : ℝ)) : ℝ) : ℂ) * Complex.log (1 + p.1)) Kc :=
      continuousOn_const.mul hlog1
    exact h.cexp
  have hfac : ContinuousOn (fun p : ℂ × ComplexSpace n =>
      ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
        (additiveChartExtension G).background p.2 (additiveOuterLeadNode hmodel G) +
        Complex.log (1 + p.1)) ^ vExp) Kc :=
    ((continuousOn_const.add hbg).add hlog1).pow _
  have hgc : ContinuousOn gfun Kc :=
    ((hpow1.mul hpow2).mul hexp).mul hfac
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hgc
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  unfold additiveGeomMidRoom at hy
  obtain ⟨hball, hQ, -, -⟩ := hy
  have hmem : (additiveThetaQ hmodel G y, y.2) ∈ Kc :=
    Set.mk_mem_prod (by rw [Metric.mem_closedBall, dist_zero_right]; exact hQ)
      (Metric.ball_subset_closedBall hball)
  have hbound : ‖gfun (additiveThetaQ hmodel G y, y.2)‖ ≤ C := hC _ hmem
  exact hbound.trans (le_max_left _ _)

end Hilbert16.AdditiveA
