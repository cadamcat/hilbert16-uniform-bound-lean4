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
/-! # Holomorphy of the bounded formal kernels -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The bounded formal kernel of an ordinary inner clock is holomorphic on the wide room.
Source: `06-additive.tex:1385–1434`. -/
theorem analyticOnNhd_additiveBoundedInner_wideRoom (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℕ) (vExp B : ℕ) :
    AnalyticOnNhd ℂ (additiveBoundedInner hmodel X G word sign n' π vExp B)
      {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} := by
  intro y hy
  unfold additiveBoundedInner
  have htarget := additiveGeomOrdDomain_subset_target X G hy.1
  have hE_y : y.2.2 ∈ (additiveChartExtension G).domain := htarget.1.1.1.1.1
  have hc0_y : y.2.2 ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
  have hroom_y : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
  obtain ⟨hq_in, _⟩ := ordinary_clock0_mem_innerRoom_on_geomOrd X G hc sign hy.1
  have hqv : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => chartClock0Ord G z.2.2) y :=
    analyticAt_comp_of (analyticAt_proj22_local y) (analyticAt_chartClock0Ord G hc0_y)
  have haθQ := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveThetaQ hmodel X G hy.1)
  have hlogQ : AnalyticAt ℂ
      (fun z => Complex.log (1 + additiveThetaQ hmodel G (z.1, z.2.2))) y :=
    (analyticAt_const.add haθQ).clog
      (slitPlane_one_add_of_norm_lt_half (lt_trans hy.2.1 (by norm_num)))
  have hbg_i : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        (additiveChartExtension G).background z.2.2 (additiveOuterLeadNode hmodel G)) y :=
    analyticAt_comp_of (analyticAt_proj22_local y)
      ((additiveChartExtension G).background_analytic _ _ hE_y)
  have hpref : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        boundedPrefactorUnit hmodel X G π.1 vExp (z.1, z.2.2)) y := by
    exact ((analyticAt_const.mul hlogQ).cexp).mul
      (((analyticAt_const.add hbg_i).add hlogQ).pow _)
  have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveSmallArgs hmodel X G hy.1
      (lt_trans hy.2.1 (by norm_num)) (lt_trans hy.2.2.1 (by norm_num)))
  have hbnd : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => chartBoundedOrd G z.2.2) y :=
    analyticAt_comp_of (analyticAt_proj22_local y)
      (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
  have hslot0 : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => z.1 (slotHQ m)) y :=
    analyticAt_comp_of (analyticAt_fst (p := y))
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (5 + 6 * m) => ℂ)
        (slotHQ m)).analyticAt y.1)
  refine hpref.mul (Finset.analyticAt_fun_sum _ fun κ0 _ =>
    Finset.analyticAt_fun_sum _ fun κ1 _ => ?_)
  have hbf := X.boundedFormal_analytic word sign n' π ![κ0, κ1]
    (chartClock0Ord G y.2.2, chartBoundedOrd G y.2.2) ⟨hq_in, hroom_y⟩
  exact (((analyticAt_comp_of (hqv.prod hbnd) hbf).mul
    ((hslot0.mul ((analyticAt_const.mul hlogQ).cexp)).pow κ0)).mul
    (((analyticAt_pi_iff.mp hargs) 2).pow κ1))

end Hilbert16.AdditiveA
