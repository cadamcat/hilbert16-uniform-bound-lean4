import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.EvalBasics
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.GeomFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.GeomRoom
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.LargeFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.LargeGenerators
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.Retest.ArrayAlgebra
/-!
# Formal monomials of a bounded inner clock as flag evaluations

For an ordinary (bounded) inner clock, every formal monomial of the terminal data
(`boundedMonomial`, `TerminalArray.lean`) is a finite sum, over the logarithm choices, of the
ordinary prefactor of the prefix values times its shift monomial times the flag evaluation of the
unit prefactor times the two generator functions `Q^{-1/d}` and `Q^{-1/d} log Q` of the geometric
presentation.
Source: `06-additive.tex:1173–1252,1389–1434`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

section Bounded

variable (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
  (G : PrimitiveFlagMap model D)

/-- The two generator functions of a bounded inner clock on the geometric presentation. -/
def additiveBoundedGenFun : Fin 2 → (Fin (5 + 6 * m) → ℂ) × ComplexSpace n → ℂ :=
  ![fun y => y.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y),
    fun y => additiveSmallArgs hmodel X G y 2]

theorem geom_an_boundedGenFun (g : Fin 2) {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y ∈ additiveGeomRoom hmodel X G) :
    AnalyticAt ℂ (additiveBoundedGenFun hmodel X G g) y := by
  fin_cases g
  · exact (geom_an_coord _ y).mul (geom_an_unitQ hmodel X G hy _)
  · exact geom_an_smallArgs hmodel X G hy 2

theorem geom_an_boundedPrefactorUnit (bpow : ℤ) (vExp : ℕ)
    {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n} (hy : y ∈ additiveGeomRoom hmodel X G) :
    AnalyticAt ℂ (boundedPrefactorUnit hmodel X G bpow vExp) y :=
  (geom_an_unitQ hmodel X G hy _).mul ((geom_an_unitLogQ hmodel X G hy).pow vExp)

/-- The unit prefactor of a bounded inner clock, as a product of flag evaluations. -/
theorem geom_ev_boundedPrefactorUnit (bpow : ℤ) (vExp : ℕ) :
    (additiveGeomPresentation hmodel X G).flagEvaluation (boundedPrefactorUnit hmodel X G bpow vExp) =
      (additiveGeomPresentation hmodel X G).flagEvaluation
          (fun y => unitPower ((bpow : ℝ) / X.denominator) (additiveThetaQ hmodel G y)) *
        (additiveGeomPresentation hmodel X G).flagEvaluation (unitLogFactorQ hmodel G) ^ vExp := by
  have h1 := teSA_geom hmodel X G fun _ hy => geom_an_unitQ hmodel X G hy ((bpow : ℝ) / X.denominator)
  have h4 := teSA_geom hmodel X G fun _ hy => geom_an_unitLogQ hmodel X G hy
  rw [← teEval_pow _ h4, ← (additiveGeomPresentation hmodel X G).flagEvaluation_mul h1
    (teSA_pow _ h4 vExp)]
  rfl

/-- The formal charge shift `exp (-(Q - q))` of a bounded inner clock. -/
theorem formalCharge_eq_ordinary {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc0 : G.clockExpression 0 = .ordinary v) :
    formalCharge G = flagMonomial m (chargeBaseShift hmodel G) *
      flagConstant m (fun t => Complex.exp (-(chartClock1Ord G (complexify t) -
        chartClock0Ord G (complexify t)))) := by
  have h1 := additiveMap_clockExpression_one hmodel G
  unfold formalCharge
  rw [h1, hc0]
  simp only [formalDecay, formalGrowth]
  have hcb : chargeBaseShift hmodel G =
      (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient := by
    unfold chargeBaseShift
    rw [hc0]
  rw [hcb]
  have hc : flagConstant (b := b) m (fun t => Complex.exp (-(chartClock1Ord G (complexify t) -
        chartClock0Ord G (complexify t)))) =
      flagConstant m (fun t => ((Real.exp
        (-(G.primary (additiveOuterPrimaryIndex hmodel G)).ordinary.value t) : ℝ) : ℂ)) *
      flagConstant m (fun t => (Real.exp (v.value t) : ℂ)) := by
    rw [← teConst_mul]
    · apply teConst_congr
      filter_upwards [eventually_chartBall G] with t ht
      rw [chartClock1Ord_real_agreement G t ht, chartClock0Ord_real_agreement G t ht, h1, hc0]
      simp only [clockOrdinaryPart_local, Complex.ofReal_exp, Complex.ofReal_neg]
      rw [← Complex.exp_add]
      congr 1
      ring
    · exact Complex.ofRealCLM.analyticAt _ |>.comp
        ((G.primary (additiveOuterPrimaryIndex hmodel G)).ordinary.analytic b
          D.ordinary_contains).neg.rexp
    · exact Complex.ofRealCLM.analyticAt _ |>.comp (v.analytic b D.ordinary_contains).rexp
  rw [hc]
  ring

/-- The prefactor identity of a bounded inner clock. -/
theorem boundedPrefactor_eq {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (N : ℕ) (π : ℤ × ℕ) :
    formalCharge G ^ N * X.terminal.outerPower G π.1 * formalClockLog D (G.clockExpression 1) ^ π.2 =
      ∑ δ : Fin π.2 → Option (Fin m),
        flagConstant m (fun t => boundedPrefactorOrd hmodel X G N π.1 δ (complexify t)) *
          flagMonomial m (boundedPrefactorShift hmodel X G N π.1 δ) *
          (additiveGeomPresentation hmodel X G).flagEvaluation
            (boundedPrefactorUnit hmodel X G π.1 (logChoiceUnitCount δ)) := by
  classical
  have hbE : complexify b ∈ (additiveChartExtension G).domain :=
    (additiveChartExtension G).ball_domain b
      (Metric.mem_ball_self (additiveChartExtension G).radius_positive)
  have hbg : ∀ u, AnalyticAt ℂ (fun w => (additiveChartExtension G).background w u) (complexify b) :=
    fun u => (additiveChartExtension G).background_analytic u _ hbE
  have hdom := geomOrd_mem_domains X G (complexify_mem_geomOrd X G)
  have hcl : ∀ (α c : ℂ) (u : Fin m), AnalyticAt ℝ (fun t : Space n =>
      Complex.exp (α * (c + (additiveChartExtension G).background (complexify t) u))) b :=
    fun α c u => teAnalyticAt_comp_complexify
      (h := fun w => Complex.exp (α * (c + (additiveChartExtension G).background w u)))
      ((analyticAt_const.mul (analyticAt_const.add (hbg u))).cexp)
  have hC : AnalyticAt ℝ (fun t : Space n => Complex.exp (-(chartClock1Ord G (complexify t) -
      chartClock0Ord G (complexify t)))) b :=
    teAnalyticAt_comp_complexify (h := fun w => Complex.exp (-(chartClock1Ord G w - chartClock0Ord G w)))
      (((analyticAt_chartClock1Ord G hdom.2.2).sub (analyticAt_chartClock0Ord G hdom.2.1)).neg.cexp)
  have hL : ∀ (uLead : Fin m) {e : ℕ} (γ' : Fin e → Option (Fin m)), AnalyticAt ℝ (fun s : Space n =>
      ∏ t, logChoiceOrd (additiveChartExtension G) uLead (complexify s) (γ' t)) b :=
    fun uLead e γ' => Finset.analyticAt_fun_prod _ fun t _ => logChoiceOrd_analyticAt G uLead (γ' t)
  rw [formalCharge_eq_ordinary hmodel G hc, outerPower_eq hmodel X G, outerLog_eq hmodel X G,
    formalLog_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [geom_ev_boundedPrefactorUnit, mul_pow, teMono_pow, ← teConst_pow hC]
  have hpo : (fun t : Space n => boundedPrefactorOrd hmodel X G N π.1 δ (complexify t)) =
      fun t => Complex.exp (-(chartClock1Ord G (complexify t) - chartClock0Ord G (complexify t))) ^ N *
        Complex.exp ((((π.1 : ℝ) / X.denominator : ℝ) : ℂ) *
          ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
            (additiveChartExtension G).background (complexify t) (additiveOuterLeadNode hmodel G))) *
        (∏ s, logChoiceOrd (additiveChartExtension G) (additiveOuterLeadNode hmodel G) (complexify t)
          (δ s)) := by
    funext t
    unfold boundedPrefactorOrd
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hsplit : flagConstant (b := b) m
      (fun t : Space n => boundedPrefactorOrd hmodel X G N π.1 δ (complexify t)) =
      flagConstant m (fun t : Space n =>
          Complex.exp (-(chartClock1Ord G (complexify t) - chartClock0Ord G (complexify t))) ^ N) *
        flagConstant m (fun t => Complex.exp ((((π.1 : ℝ) / X.denominator : ℝ) : ℂ) *
          ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
            (additiveChartExtension G).background (complexify t) (additiveOuterLeadNode hmodel G)))) *
        flagConstant m (fun t => ∏ s, logChoiceOrd (additiveChartExtension G)
          (additiveOuterLeadNode hmodel G) (complexify t) (δ s)) := by
    rw [hpo, teConst_mul, teConst_mul]
    all_goals first
      | exact hL _ δ | exact hcl _ _ _ | exact hC.pow N
      | exact (hC.pow N).mul (hcl _ _ _)
  rw [hsplit]
  have hsh : boundedPrefactorShift hmodel X G N π.1 δ =
      (N : ℝ) • chargeBaseShift hmodel G +
        -(((π.1 : ℝ) / X.denominator) • F.coefficient (additiveOuterLeadNode hmodel G)) +
        ∑ t, logChoiceShift F (additiveOuterLeadNode hmodel G) (δ t) := by
    unfold boundedPrefactorShift
    abel
  rw [hsh, ← teMono_mul, ← teMono_mul]
  ring

theorem boundedGenerator_eq {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (g : Fin 2) :
    X.terminal.boundedGenerator G g =
      (additiveGeomPresentation hmodel X G).flagEvaluation (additiveBoundedGenFun hmodel X G g) := by
  classical
  set P := additiveGeomPresentation hmodel X G
  have sQ : P.SmallAnalytic (fun y => unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y)) :=
    teSA_geom hmodel X G fun _ hy => geom_an_unitQ hmodel X G hy _
  have sLQ : P.SmallAnalytic (unitLogFactorQ hmodel G) :=
    teSA_geom hmodel X G fun _ hy => geom_an_unitLogQ hmodel X G hy
  have hsaLin : P.SmallAnalytic (fun y => y.1 (slotHQ m) * unitLogFactorQ hmodel G y +
      ∑ u : Fin m, if F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0 then
        ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) * y.1 (slotBlock 1 u) else 0) := by
    refine teSA_add P (teSA_mul P (teSA_coord P _) sLQ) (teSA_sum P _ fun u _ => ?_)
    split_ifs
    · exact teSA_mul P (teSA_const P _) (teSA_coord P _)
    · exact teSA_const P 0
  fin_cases g
  · show X.terminal.outerPower G (-1) = P.flagEvaluation (fun y => y.1 (slotHQ m) *
      unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y))
    rw [P.flagEvaluation_mul (teSA_coord P _) sQ, outerInv_eq hmodel X G]
  · have hf : additiveBoundedGenFun hmodel X G 1 = fun y =>
        unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y) *
        (y.1 (slotHQ m) * unitLogFactorQ hmodel G y +
          ∑ u : Fin m, if F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0 then
            ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) * y.1 (slotBlock 1 u) else 0) := by
      funext y
      show additiveSmallArgs hmodel X G y 2 = _
      simp only [additiveSmallArgs, hc]
      rfl
    show X.terminal.outerPower G (-1) * formalClockLog D (G.clockExpression 1) =
      P.flagEvaluation (additiveBoundedGenFun hmodel X G 1)
    rw [hf, P.flagEvaluation_mul sQ hsaLin,
      geom_ev_logLinear hmodel X G (slotHQ m) 1 _ sLQ (fun u hu => geom_ev_block1 hmodel X G u hu),
      outerInv_eq hmodel X G, outerLog_eq' hmodel X G]
    ring

/-- Every formal monomial of a bounded inner clock as flag evaluations. -/
theorem boundedMonomial_eq {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (p : ℕ × (ℤ × ℕ) × (Fin 2 → ℕ)) :
    X.terminal.boundedMonomial G p =
      ∑ δ : Fin p.2.1.2 → Option (Fin m),
        flagConstant m (fun t => boundedPrefactorOrd hmodel X G p.1 p.2.1.1 δ (complexify t)) *
          flagMonomial m (boundedPrefactorShift hmodel X G p.1 p.2.1.1 δ) *
          (additiveGeomPresentation hmodel X G).flagEvaluation (fun y =>
            boundedPrefactorUnit hmodel X G p.2.1.1 (logChoiceUnitCount δ) y *
              ∏ g, additiveBoundedGenFun hmodel X G g y ^ p.2.2 g) := by
  classical
  set P := additiveGeomPresentation hmodel X G
  have sg : ∀ g, P.SmallAnalytic (additiveBoundedGenFun hmodel X G g) :=
    fun g => teSA_geom hmodel X G fun _ hy => geom_an_boundedGenFun hmodel X G g hy
  have sprod : P.SmallAnalytic (fun y => ∏ g, additiveBoundedGenFun hmodel X G g y ^ p.2.2 g) :=
    teSA_prod P _ fun g _ => teSA_pow P (sg g) _
  have hgen : ∏ g, X.terminal.boundedGenerator G g ^ p.2.2 g =
      P.flagEvaluation (fun y => ∏ g, additiveBoundedGenFun hmodel X G g y ^ p.2.2 g) := by
    rw [teEval_prod P _ fun g _ => teSA_pow P (sg g) _]
    refine Finset.prod_congr rfl fun g _ => ?_
    rw [teEval_pow P (sg g), boundedGenerator_eq hmodel X G hc g]
  unfold AdditiveATerminalData.boundedMonomial
  rw [boundedPrefactor_eq hmodel X G hc p.1 p.2.1, hgen, Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [mul_assoc, ← P.flagEvaluation_mul (teSA_geom hmodel X G fun _ hy =>
    geom_an_boundedPrefactorUnit hmodel X G _ _ hy) sprod]

end Bounded

end Hilbert16.AdditiveA
