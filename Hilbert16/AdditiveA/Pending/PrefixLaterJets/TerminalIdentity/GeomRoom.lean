import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.EvalBasics
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.ThetaInner
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.ThetaOuter
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.UnitLogSeries
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.UnitPowerSeries
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# The geometric presentation and the formal clock functions

The room of the geometric presentation of an additive flag map, the flag evaluations of its
small arguments, and the formal powers, logarithms and charge shift of the clocks written as
constants times shift monomials times flag evaluations of functions of the small arguments.
Source: `06-additive.tex:1185–1252,1713–1748`; `07-regular.tex:478–509`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

section Room

variable (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
  (G : PrimitiveFlagMap model D)

theorem geomOrd_mem_domains {w : ComplexSpace n} (hw : w ∈ additiveGeomOrdDomain X G) :
    w ∈ (additiveChartExtension G).domain ∧ w ∈ (additiveChartData G).clock0.domain ∧
      w ∈ (additiveChartData G).clock1.domain :=
  ⟨(additiveGeomOrdDomain_subset_target X G hw).1.1.1.1.1,
    (additiveGeomOrdDomain_subset_target X G hw).1.1.1.1.2,
    (additiveGeomOrdDomain_subset_target X G hw).1.1.1.2⟩

theorem complexify_mem_geomOrd : complexify b ∈ additiveGeomOrdDomain X G :=
  Metric.mem_ball_self (by linarith [additiveOrdRadius_pos X G])

theorem additiveThetaQ_zero (w : ComplexSpace n) :
    additiveThetaQ hmodel G ((fun _ => (0 : ℂ)), w) = 0 := by
  unfold additiveThetaQ
  simp

theorem additiveThetaInner_zero (w : ComplexSpace n) :
    additiveThetaInner G ((fun _ => (0 : ℂ)), w) = 0 := by
  unfold additiveThetaInner
  split <;> simp

private theorem geomSmallArgs_zero_mem (w : ComplexSpace n) (hw : w ∈ additiveGeomOrdDomain X G) :
    additiveSmallArgs hmodel X G ((fun _ => (0 : ℂ)), w) ∈
      Metric.ball (0 : Fin 5 → ℂ) (X.radius / 2) := by
  have hR : 0 < X.radius / 2 := half_pos X.radius_positive
  have hT : w ∈ additiveOrdTarget X G := additiveGeomOrdDomain_subset_target X G hw
  rw [mem_ball_zero_iff, pi_norm_lt_iff hR]
  intro i
  unfold additiveSmallArgs
  cases hc : G.clockExpression 0 with
  | primary r0 =>
      fin_cases i <;> simp [hR]
  | ordinary v =>
      have hM := hT.2.2.2.2
      simp only [hc] at hM
      have hMg := (germ_mem_additiveOrdTarget X G).2.2.2.2
      have hc0 : chartClock0Ord G (complexify b) = ((v.value b : ℝ) : ℂ) := by
        rw [chartClock0Ord_real_agreement G b
          (Metric.mem_ball_self (additiveChartExtension G).radius_positive), hc]
        rfl
      simp only [hc] at hMg
      rw [hc0] at hMg
      have hcb : ‖chargePower X.denominator (-1) (chartClock0Ord G w) *
          Complex.log (chartClock0Ord G w)‖ < X.radius / 2 := by
        linarith [hM.2.2, hMg.2.2]
      fin_cases i
      all_goals first
        | (simp [hR]; done)
        | simpa [hR] using hcb

theorem geomRoom_zero_mem_of (w : ComplexSpace n) (hw : w ∈ additiveGeomOrdDomain X G) :
    ((fun _ => (0 : ℂ)), w) ∈ additiveGeomRoom hmodel X G := by
  refine ⟨hw, ?_, ?_, geomSmallArgs_zero_mem hmodel X G w hw⟩
  · rw [additiveThetaQ_zero]
    norm_num
  · rw [additiveThetaInner_zero]
    norm_num

theorem geomRoom_zero_mem :
    ((0 : Fin (5 + 6 * m) → ℂ), complexify b) ∈ additiveGeomRoom hmodel X G :=
  geomRoom_zero_mem_of hmodel X G _ (complexify_mem_geomOrd X G)

theorem isOpen_geomRoom : IsOpen (additiveGeomRoom hmodel X G) :=
  (additiveGeomPresentation hmodel X G).room_open

/-- A function analytic on the room of the geometric presentation is small analytic. -/
theorem teSA_geom {f : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n → ℂ}
    (hf : AnalyticOnNhd ℂ f (additiveGeomRoom hmodel X G)) :
    (additiveGeomPresentation hmodel X G).SmallAnalytic f :=
  teSA_of_open (additiveGeomPresentation hmodel X G) (isOpen_geomRoom hmodel X G)
    (geomRoom_zero_mem hmodel X G) hf

/-! ### Analytic functions on the room -/

theorem geom_an_coord (s : Fin (5 + 6 * m)) (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) :
    AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n => z.1 s) y :=
  analyticAt_pi_iff.mp analyticAt_fst s

theorem geom_an_bg {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y ∈ additiveGeomRoom hmodel X G) (u : Fin m) :
    AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n =>
      (additiveChartExtension G).background z.2 u) y :=
  ((additiveChartExtension G).background_analytic u y.2
    (geomOrd_mem_domains X G hy.1).1).comp analyticAt_snd

theorem geom_an_thetaQ {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y ∈ additiveGeomRoom hmodel X G) : AnalyticAt ℂ (additiveThetaQ hmodel G) y :=
  analyticAt_additiveThetaQ hmodel X G hy.1

theorem geom_an_thetaInner {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y ∈ additiveGeomRoom hmodel X G) : AnalyticAt ℂ (additiveThetaInner G) y :=
  analyticAt_additiveThetaInner X G hy.1

theorem geom_an_logQ {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y ∈ additiveGeomRoom hmodel X G) :
    AnalyticAt ℂ (fun z => Complex.log (1 + additiveThetaQ hmodel G z)) y :=
  (analyticAt_const.add (geom_an_thetaQ hmodel X G hy)).clog
    (slitPlane_one_add_of_norm_lt_half (lt_trans hy.2.1 (by norm_num)))

theorem geom_an_logInner {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y ∈ additiveGeomRoom hmodel X G) :
    AnalyticAt ℂ (fun z => Complex.log (1 + additiveThetaInner G z)) y :=
  (analyticAt_const.add (geom_an_thetaInner hmodel X G hy)).clog
    (slitPlane_one_add_of_norm_lt_half (lt_trans hy.2.2.1 (by norm_num)))

theorem geom_an_unitQ {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y ∈ additiveGeomRoom hmodel X G) (α : ℝ) :
    AnalyticAt ℂ (fun z => unitPower α (additiveThetaQ hmodel G z)) y :=
  (analyticAt_const.mul (geom_an_logQ hmodel X G hy)).cexp

theorem geom_an_unitInner {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y ∈ additiveGeomRoom hmodel X G) (α : ℝ) :
    AnalyticAt ℂ (fun z => unitPower α (additiveThetaInner G z)) y :=
  (analyticAt_const.mul (geom_an_logInner hmodel X G hy)).cexp

theorem geom_an_smallArgs {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y ∈ additiveGeomRoom hmodel X G) (i : Fin 5) :
    AnalyticAt ℂ (fun z => additiveSmallArgs hmodel X G z i) y :=
  analyticAt_pi_iff.mp (analyticAt_additiveSmallArgs hmodel X G hy.1
    (lt_trans hy.2.1 (by norm_num)) (lt_trans hy.2.2.1 (by norm_num))) i

theorem geom_sa_thetaQ :
    (additiveGeomPresentation hmodel X G).SmallAnalytic (additiveThetaQ hmodel G) :=
  teSA_geom hmodel X G fun _ hy => geom_an_thetaQ hmodel X G hy

theorem geom_sa_thetaInner :
    (additiveGeomPresentation hmodel X G).SmallAnalytic (additiveThetaInner G) :=
  teSA_geom hmodel X G fun _ hy => geom_an_thetaInner hmodel X G hy

/-! ### Real agreement at the base point -/

theorem eventually_chartBall :
    ∀ᶠ t in 𝓝 b, t ∈ Metric.ball b (additiveChartExtension G).radius :=
  Metric.ball_mem_nhds b (additiveChartExtension G).radius_positive

theorem chartBg_analyticAt (u : Fin m) :
    AnalyticAt ℝ (fun t : Space n => (additiveChartExtension G).background (complexify t) u) b :=
  teAnalyticAt_comp_complexify ((additiveChartExtension G).background_analytic u _
    ((additiveChartExtension G).ball_domain b
      (Metric.mem_ball_self (additiveChartExtension G).radius_positive)))

include X in
theorem chartClock0Ord_analyticAt :
    AnalyticAt ℝ (fun t : Space n => chartClock0Ord G (complexify t)) b :=
  teAnalyticAt_comp_complexify (analyticAt_chartClock0Ord G
    (geomOrd_mem_domains X G (complexify_mem_geomOrd X G)).2.1)

include X in
theorem chartClock1Ord_analyticAt :
    AnalyticAt ℝ (fun t : Space n => chartClock1Ord G (complexify t)) b :=
  teAnalyticAt_comp_complexify (analyticAt_chartClock1Ord G
    (geomOrd_mem_domains X G (complexify_mem_geomOrd X G)).2.2)

end Room

end Hilbert16.AdditiveA
