import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.EvalBasics
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.GeomRoom
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.ThetaInner
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.ThetaOuter
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.UnitLogSeries
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.UnitPowerSeries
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
import Hilbert16.OneRateLayers.Pending.FlagEvaluationAdd
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoordinate
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Formal clock functions as flag evaluations on the geometric presentation

The formal rational powers, logarithms and charge shift of the clocks of an additive flag map
(`TerminalArray.lean`) are constants times shift monomials times flag evaluations of the
corresponding functions of the small arguments of the geometric presentation.
Source: `06-additive.tex:1185–1252`; `07-regular.tex:478–509`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

section Slots

variable (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
  (G : PrimitiveFlagMap model D)

theorem geomExp_scalar (idx : ℕ) (h : idx < 5) :
    additiveGeomExponent hmodel X G ⟨idx, by omega⟩ = additiveGeomScalarExp hmodel X G idx := by
  unfold additiveGeomExponent
  rw [dif_pos h]

theorem geomFactor_scalar (idx : ℕ) (h : idx < 5) :
    additiveGeomFactor hmodel X G ⟨idx, by omega⟩ = additiveGeomScalarFactor hmodel X G idx := by
  unfold additiveGeomFactor
  rw [dif_pos h]

private theorem slotBlock_div (blk : Fin 6) (u : Fin m) :
    ((slotBlock blk u).val - 5) / m = blk.val ∧ ((slotBlock blk u).val - 5) % m = u.val := by
  have hu := u.isLt
  have hval : (slotBlock blk u).val - 5 = u.val + m * blk.val := by
    simp only [slotBlock]
    ring_nf
    omega
  rw [hval]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt hu, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]

theorem geomExp_block (blk : Fin 6) (u : Fin m) :
    additiveGeomExponent hmodel X G (slotBlock blk u) = additiveGeomBlockExp hmodel X G blk.val u := by
  have hge : ¬ (slotBlock blk u).val < 5 := by simp only [slotBlock]; omega
  obtain ⟨h1, h2⟩ := slotBlock_div blk u
  unfold additiveGeomExponent
  rw [dif_neg hge]
  have key : ∀ (q : ℕ) (_ : q = blk.val) (r : Fin m) (_ : r = u),
      additiveGeomBlockExp hmodel X G q r = additiveGeomBlockExp hmodel X G blk.val u := by
    rintro q rfl r rfl; rfl
  exact key _ h1 _ (Fin.ext h2)

theorem geomFactor_block (blk : Fin 6) (u : Fin m) :
    additiveGeomFactor hmodel X G (slotBlock blk u) = additiveGeomBlockFactor hmodel X G blk.val u := by
  have hge : ¬ (slotBlock blk u).val < 5 := by simp only [slotBlock]; omega
  obtain ⟨h1, h2⟩ := slotBlock_div blk u
  unfold additiveGeomFactor
  rw [dif_neg hge]
  have key : ∀ (q : ℕ) (_ : q = blk.val) (r : Fin m) (_ : r = u),
      additiveGeomBlockFactor hmodel X G q r = additiveGeomBlockFactor hmodel X G blk.val u := by
    rintro q rfl r rfl; rfl
  exact key _ h1 _ (Fin.ext h2)

/-- The flag evaluation of a small argument of the geometric presentation. -/
theorem geom_ev_slot (t : Fin (5 + 6 * m)) :
    (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 t) =
      flagMonomial m (additiveGeomExponent hmodel X G t) *
        flagConstant m (fun s => additiveGeomFactor hmodel X G t (complexify s)) :=
  (additiveGeomPresentation hmodel X G).flagEvaluation_coordinate t

end Slots

section Formal

variable (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
  (G : PrimitiveFlagMap model D)

theorem terminal_denominator : X.terminal.denominator = X.denominator := rfl

/-- The formal rational power `Q^{j/d}` of the outer clock. -/
theorem outerPower_eq (j : ℤ) :
    X.terminal.outerPower G j =
      flagMonomial m (-(((j : ℝ) / X.denominator) • F.coefficient (additiveOuterLeadNode hmodel G))) *
      flagConstant m (fun t => Complex.exp ((((j : ℝ) / X.denominator : ℝ) : ℂ) *
        ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          (additiveChartExtension G).background (complexify t) (additiveOuterLeadNode hmodel G)))) *
      (additiveGeomPresentation hmodel X G).flagEvaluation
        (fun y => unitPower ((j : ℝ) / X.denominator) (additiveThetaQ hmodel G y)) := by
  have h1 := additiveMap_clockExpression_one hmodel G
  unfold AdditiveATerminalData.outerPower
  rw [h1, terminal_denominator]
  simp only [formalClockPower]
  rw [flagEvaluation_unitPower _ (geom_sa_thetaQ hmodel X G) (additiveThetaQ_zero hmodel G),
    flagEvaluation_additiveThetaQ]
  congr 2
  apply teConst_congr
  filter_upwards [eventually_chartBall G] with t ht
  rw [(additiveChartExtension G).real_agreement t ht]
  simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_add]
  rfl

/-- The formal rational power `q^{j/d}` of a primary inner clock. -/
theorem innerPower_eq {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) (j : ℤ) :
    X.terminal.innerPower G j =
      flagMonomial m (-(((j : ℝ) / X.denominator) • F.coefficient (primaryLead (G.primary r0)))) *
      flagConstant m (fun t => Complex.exp ((((j : ℝ) / X.denominator : ℝ) : ℂ) *
        ((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℂ) +
          (additiveChartExtension G).background (complexify t) (primaryLead (G.primary r0))))) *
      (additiveGeomPresentation hmodel X G).flagEvaluation
        (fun y => unitPower ((j : ℝ) / X.denominator) (additiveThetaInner G y)) := by
  unfold AdditiveATerminalData.innerPower
  rw [hc, terminal_denominator]
  simp only [formalClockPower]
  rw [flagEvaluation_unitPower _ (geom_sa_thetaInner hmodel X G) (additiveThetaInner_zero G),
    flagEvaluation_additiveThetaInner hmodel X G hc]
  congr 2
  apply teConst_congr
  filter_upwards [eventually_chartBall G] with t ht
  rw [(additiveChartExtension G).real_agreement t ht]
  simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_add]

/-- The formal flag scale with a complex chart background. -/
theorem formalScale_eq (u : Fin m) :
    formalScale D u = flagMonomial (b := b) m (-(F.coefficient u)) *
      flagConstant m (fun t => Complex.exp ((additiveChartExtension G).background (complexify t) u)) := by
  unfold formalScale
  congr 1
  apply teConst_congr
  filter_upwards [eventually_chartBall G] with t ht
  rw [(additiveChartExtension G).real_agreement t ht, Complex.ofReal_exp]

theorem chartExpBg_analyticAt (u : Fin m) :
    AnalyticAt ℝ (fun t : Space n =>
      Complex.exp ((additiveChartExtension G).background (complexify t) u)) b :=
  teAnalyticAt_comp_complexify (h := fun w => Complex.exp ((additiveChartExtension G).background w u))
    ((additiveChartExtension G).background_analytic u _
      ((additiveChartExtension G).ball_domain b
        (Metric.mem_ball_self (additiveChartExtension G).radius_positive))).cexp

/-- A logarithm choice term: the unit logarithm `U` for `none`, a scale term for `some v`. -/
def logChoiceTerm (uLead : Fin m) (U : FlagArray m n b) (o : Option (Fin m)) : FlagArray m n b :=
  flagConstant m (fun t => logChoiceOrd (additiveChartExtension G) uLead (complexify t) o) *
    flagMonomial m (logChoiceShift F uLead o) * (if o = none then U else 1)

theorem logChoiceTerm_none (uLead : Fin m) (U : FlagArray m n b) :
    logChoiceTerm G uLead U none = U := by
  unfold logChoiceTerm
  simp only [logChoiceOrd, logChoiceShift, ↓reduceIte]
  rw [teConst_one, teMono_zero, one_mul, one_mul]

theorem logChoiceTerm_some (uLead : Fin m) (U : FlagArray m n b) (v : Fin m) :
    logChoiceTerm G uLead U (some v) =
      flagConstant m (fun _ => (F.coefficient uLead v : ℂ)) * formalScale D v := by
  unfold logChoiceTerm
  rw [formalScale_eq G v, if_neg (Option.some_ne_none v), mul_one]
  by_cases hv : F.coefficient uLead v ≠ 0
  · simp only [logChoiceOrd, logChoiceShift, if_pos hv]
    rw [teConst_mul (g₁ := fun _ => (F.coefficient uLead v : ℂ)) analyticAt_const
      (chartExpBg_analyticAt G v)]
    ring
  · have hv0 : F.coefficient uLead v = 0 := not_ne_iff.mp hv
    simp only [logChoiceOrd, logChoiceShift, hv0, ne_eq, not_true_eq_false, ↓reduceIte,
      Complex.ofReal_zero]
    rw [teConst_zero, zero_mul, zero_mul]

/-- A formal clock logarithm as the sum of its logarithm choice terms. -/
theorem formalLog_eq_sum (uLead : Fin m) (U : FlagArray m n b) :
    U + ∑ j, flagConstant m (fun _ => (F.coefficient uLead j : ℂ)) * formalScale D j =
      ∑ o : Option (Fin m), logChoiceTerm G uLead U o := by
  rw [Fintype.sum_option, logChoiceTerm_none]
  congr 1
  exact Finset.sum_congr rfl fun v _ => (logChoiceTerm_some G uLead U v).symm

theorem geom_sa_ordinary {h : ComplexSpace n → ℂ}
    (hh : AnalyticOnNhd ℂ h (additiveChartExtension G).domain) :
    (additiveGeomPresentation hmodel X G).SmallAnalytic (fun y => h y.2) :=
  teSA_ordinary _ h (additiveChartExtension G).domain_open
    ((additiveChartExtension G).ball_domain b
      (Metric.mem_ball_self (additiveChartExtension G).radius_positive)) hh

/-- The flag evaluation of a unit logarithm `log c + β_u + log (1 + θ)`. -/
theorem geom_ev_unitLog (c : ℝ) (u : Fin m) {θ : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n → ℂ}
    (hθ : AnalyticOnNhd ℂ (fun y => Complex.log (1 + θ y)) (additiveGeomRoom hmodel X G))
    (hθs : (additiveGeomPresentation hmodel X G).SmallAnalytic θ)
    (hθ0 : ∀ w : ComplexSpace n, θ (0, w) = 0) :
    (additiveGeomPresentation hmodel X G).flagEvaluation
        (fun y => (c : ℂ) + (additiveChartExtension G).background y.2 u + Complex.log (1 + θ y)) =
      flagConstant m (fun t => (c : ℂ) + (additiveChartExtension G).background (complexify t) u) +
        constantSeries logCoefficient ((additiveGeomPresentation hmodel X G).flagEvaluation θ) := by
  have hord : AnalyticOnNhd ℂ (fun w => (c : ℂ) + (additiveChartExtension G).background w u)
      (additiveChartExtension G).domain :=
    fun w hw => analyticAt_const.add ((additiveChartExtension G).background_analytic u w hw)
  rw [(additiveGeomPresentation hmodel X G).flagEvaluation_add (f := fun y => (c : ℂ) +
      (additiveChartExtension G).background y.2 u) (geom_sa_ordinary hmodel X G hord)
      (teSA_geom hmodel X G hθ)]
  have hO := teEval_ordinary (additiveGeomPresentation hmodel X G)
    (fun w => (c : ℂ) + (additiveChartExtension G).background w u)
  dsimp only at hO
  rw [hO, flagEvaluation_log_one_add _ hθs hθ0]

/-- The formal logarithm of the outer clock as a sum of logarithm choice terms. -/
theorem outerLog_eq :
    formalClockLog D (G.clockExpression 1) =
      ∑ o : Option (Fin m), logChoiceTerm G (additiveOuterLeadNode hmodel G)
        ((additiveGeomPresentation hmodel X G).flagEvaluation (unitLogFactorQ hmodel G)) o := by
  have h1 := additiveMap_clockExpression_one hmodel G
  rw [← formalLog_eq_sum]
  unfold unitLogFactorQ
  rw [geom_ev_unitLog hmodel X G _ _ (fun _ hy => geom_an_logQ hmodel X G hy)
    (geom_sa_thetaQ hmodel X G) (additiveThetaQ_zero hmodel G), flagEvaluation_additiveThetaQ, h1]
  simp only [formalClockLog]
  have hc : flagConstant (b := b) m (fun t => ((Real.log ((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient
        (primaryLead (G.primary (additiveOuterPrimaryIndex hmodel G)))) +
        D.background t (primaryLead (G.primary (additiveOuterPrimaryIndex hmodel G))) : ℝ) : ℂ)) =
      flagConstant m (fun t => (Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
        (additiveChartExtension G).background (complexify t) (additiveOuterLeadNode hmodel G)) := by
    apply teConst_congr
    filter_upwards [eventually_chartBall G] with t ht
    rw [(additiveChartExtension G).real_agreement t ht]
    push_cast
    rfl
  rw [hc]
  have hi : primaryLead (G.primary (additiveOuterPrimaryIndex hmodel G)) =
      additiveOuterLeadNode hmodel G := rfl
  simp only [hi]
  ring

/-- The formal logarithm of a primary inner clock as a sum of logarithm choice terms. -/
theorem innerLog_eq {r0 : Fin G.primaryCount} (hc0 : G.clockExpression 0 = .primary r0) :
    formalClockLog D (G.clockExpression 0) =
      ∑ o : Option (Fin m), logChoiceTerm G (primaryLead (G.primary r0))
        ((additiveGeomPresentation hmodel X G).flagEvaluation (unitLogFactorInner G r0)) o := by
  rw [← formalLog_eq_sum]
  unfold unitLogFactorInner
  rw [geom_ev_unitLog hmodel X G _ _ (fun _ hy => geom_an_logInner hmodel X G hy)
    (geom_sa_thetaInner hmodel X G) (additiveThetaInner_zero G),
    flagEvaluation_additiveThetaInner hmodel X G hc0, hc0]
  simp only [formalClockLog]
  have hc : flagConstant (b := b) m (fun t => ((Real.log ((G.primary r0).coefficient
        (primaryLead (G.primary r0))) + D.background t (primaryLead (G.primary r0)) : ℝ) : ℂ)) =
      flagConstant m (fun t => (Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℂ) +
        (additiveChartExtension G).background (complexify t) (primaryLead (G.primary r0))) := by
    apply teConst_congr
    filter_upwards [eventually_chartBall G] with t ht
    rw [(additiveChartExtension G).real_agreement t ht]
    push_cast
    rfl
  rw [hc]
  ring

/-- The formal charge shift `exp (-(Q - q))` of a primary inner clock. -/
theorem formalCharge_eq {r0 : Fin G.primaryCount} (hc0 : G.clockExpression 0 = .primary r0) :
    formalCharge G = flagMonomial m (chargeBaseShift hmodel G) *
      flagConstant m (fun t => Complex.exp (-(chartClock1Ord G (complexify t) -
        chartClock0Ord G (complexify t)))) := by
  have h1 := additiveMap_clockExpression_one hmodel G
  unfold formalCharge
  rw [h1, hc0]
  simp only [formalDecay, formalGrowth]
  have hcb : chargeBaseShift hmodel G = (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient -
      (G.primary r0).coefficient := by
    unfold chargeBaseShift
    rw [hc0]
  rw [hcb, sub_eq_add_neg, ← teMono_mul]
  have hc : flagConstant (b := b) m (fun t => Complex.exp (-(chartClock1Ord G (complexify t) -
        chartClock0Ord G (complexify t)))) =
      flagConstant m (fun t => ((Real.exp (-(G.primary (additiveOuterPrimaryIndex hmodel G)).ordinary.value t) : ℝ) : ℂ)) *
      flagConstant m (fun t => ((Real.exp ((G.primary r0).ordinary.value t) : ℝ) : ℂ)) := by
    rw [← teConst_mul]
    · apply teConst_congr
      filter_upwards [eventually_chartBall G] with t ht
      rw [chartClock1Ord_real_agreement G t ht, chartClock0Ord_real_agreement G t ht, h1, hc0]
      simp only [clockOrdinaryPart_local, Complex.ofReal_exp, Complex.ofReal_neg]
      rw [← Complex.exp_add]
      congr 1
      ring
    · exact Complex.ofRealCLM.analyticAt _ |>.comp
        ((G.primary (additiveOuterPrimaryIndex hmodel G)).ordinary.analytic b D.ordinary_contains).neg.rexp
    · exact Complex.ofRealCLM.analyticAt _ |>.comp
        ((G.primary r0).ordinary.analytic b D.ordinary_contains).rexp
  rw [hc]
  ring

end Formal

end Hilbert16.AdditiveA
