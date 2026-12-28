import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.EvalBasics
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.GeomFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.GeomRoom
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
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.TaylorGerm
/-!
# Formal monomials of a large inner clock as flag evaluations

For a primary inner clock, every formal monomial of the terminal data (`largeMonomial`,
`TerminalArray.lean`) is a finite sum, over the logarithm choices, of the ordinary prefactor of the
prefix values times its shift monomial times the flag evaluation of the unit prefactor times the
generator functions of the geometric presentation (`additiveLargeGenFun`).
Source: `06-additive.tex:1173–1252,1713–1748`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-! ### Constants -/

theorem teConst_prod {ι : Type*} (s : Finset ι) {g : ι → Space n → ℂ}
    (hg : ∀ i ∈ s, AnalyticAt ℝ (g i) b) :
    flagConstant (b := b) m (fun t => ∏ i ∈ s, g i t) = ∏ i ∈ s, flagConstant (b := b) m (g i) := by
  unfold flagConstant
  rw [teGerm_prod s hg, map_prod]

theorem teConst_pow {g : Space n → ℂ} (hg : AnalyticAt ℝ g b) (j : ℕ) :
    flagConstant (b := b) m (fun t => g t ^ j) = flagConstant (b := b) m g ^ j := by
  unfold flagConstant
  rw [teGerm_pow hg, map_pow]

/-- A power of a sum is the sum over choice functions of the products. -/
theorem sum_pow_choices {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → R) (e : ℕ) : (∑ o, f o) ^ e = ∑ γ : Fin e → ι, ∏ t, f (γ t) := by
  rw [← Fin.prod_const e (∑ o, f o)]
  exact Finset.prod_univ_sum (fun _ => Finset.univ) (fun _ o => f o) |>.trans (by simp)

section Large

variable (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
  (G : PrimitiveFlagMap model D)

theorem logChoiceOrd_analyticAt (uLead : Fin m) (o : Option (Fin m)) :
    AnalyticAt ℝ (fun t : Space n =>
      logChoiceOrd (additiveChartExtension G) uLead (complexify t) o) b := by
  cases o with
  | none => exact analyticAt_const
  | some v =>
      simp only [logChoiceOrd]
      split_ifs
      · exact analyticAt_const.mul (chartExpBg_analyticAt G v)
      · exact analyticAt_const

/-- A product of logarithm choice terms. -/
theorem prod_logChoiceTerm (uLead : Fin m) (U : FlagArray m n b) {e : ℕ}
    (γ : Fin e → Option (Fin m)) :
    ∏ t, logChoiceTerm G uLead U (γ t) =
      flagConstant m (fun s => ∏ t, logChoiceOrd (additiveChartExtension G) uLead (complexify s) (γ t)) *
        flagMonomial m (∑ t, logChoiceShift F uLead (γ t)) * U ^ logChoiceUnitCount γ := by
  classical
  unfold logChoiceTerm
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, teMono_sum,
    teConst_prod _ (fun t _ => logChoiceOrd_analyticAt G uLead (γ t)), Finset.prod_ite,
    Finset.prod_const_one, mul_one, Finset.prod_const]
  rfl

/-- A power of a formal clock logarithm, expanded over the logarithm choices. -/
theorem formalLog_pow (uLead : Fin m) (U : FlagArray m n b) (e : ℕ) :
    (∑ o : Option (Fin m), logChoiceTerm G uLead U o) ^ e =
      ∑ γ : Fin e → Option (Fin m),
        flagConstant m (fun s => ∏ t, logChoiceOrd (additiveChartExtension G) uLead (complexify s) (γ t)) *
          flagMonomial m (∑ t, logChoiceShift F uLead (γ t)) * U ^ logChoiceUnitCount γ := by
  classical
  rw [sum_pow_choices]
  exact Finset.sum_congr rfl fun γ _ => prod_logChoiceTerm G uLead U γ

theorem geom_an_unitLogQ {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y ∈ additiveGeomRoom hmodel X G) : AnalyticAt ℂ (unitLogFactorQ hmodel G) y :=
  (analyticAt_const.add (geom_an_bg hmodel X G hy _)).add (geom_an_logQ hmodel X G hy)

theorem geom_an_unitLogInner (r0 : Fin G.primaryCount) {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y ∈ additiveGeomRoom hmodel X G) : AnalyticAt ℂ (unitLogFactorInner G r0) y :=
  (analyticAt_const.add (geom_an_bg hmodel X G hy _)).add (geom_an_logInner hmodel X G hy)

theorem geom_an_largePrefactorUnit (r0 : Fin G.primaryCount) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ)
    {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n} (hy : y ∈ additiveGeomRoom hmodel X G) :
    AnalyticAt ℂ (largePrefactorUnit hmodel X G r0 π uExp vExp) y :=
  (((geom_an_unitInner hmodel X G hy _).mul (geom_an_unitQ hmodel X G hy _)).mul
    ((geom_an_unitLogInner hmodel X G r0 hy).pow uExp)).mul
    ((geom_an_unitLogQ hmodel X G hy).pow vExp)

/-- The unit prefactor of a large inner clock, as a product of flag evaluations. -/
theorem geom_ev_largePrefactorUnit (r0 : Fin G.primaryCount) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ) :
    (additiveGeomPresentation hmodel X G).flagEvaluation (largePrefactorUnit hmodel X G r0 π uExp vExp) =
      (additiveGeomPresentation hmodel X G).flagEvaluation
          (fun y => unitPower ((π.1 : ℝ) / X.denominator) (additiveThetaInner G y)) *
        (additiveGeomPresentation hmodel X G).flagEvaluation
          (fun y => unitPower ((π.2.1 : ℝ) / X.denominator) (additiveThetaQ hmodel G y)) *
        (additiveGeomPresentation hmodel X G).flagEvaluation (unitLogFactorInner G r0) ^ uExp *
        (additiveGeomPresentation hmodel X G).flagEvaluation (unitLogFactorQ hmodel G) ^ vExp := by
  have sa := fun {f : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n → ℂ}
    (h : ∀ y ∈ additiveGeomRoom hmodel X G, AnalyticAt ℂ f y) => teSA_geom hmodel X G h
  have h1 := sa fun _ hy => geom_an_unitInner hmodel X G hy ((π.1 : ℝ) / X.denominator)
  have h2 := sa fun _ hy => geom_an_unitQ hmodel X G hy ((π.2.1 : ℝ) / X.denominator)
  have h3 := sa fun _ hy => geom_an_unitLogInner hmodel X G r0 hy
  have h4 := sa fun _ hy => geom_an_unitLogQ hmodel X G hy
  have e1 := (additiveGeomPresentation hmodel X G).flagEvaluation_mul h1 h2
  have e2 := (additiveGeomPresentation hmodel X G).flagEvaluation_mul (teSA_mul _ h1 h2)
    (teSA_pow _ h3 uExp)
  have e3 := (additiveGeomPresentation hmodel X G).flagEvaluation_mul
    (teSA_mul _ (teSA_mul _ h1 h2) (teSA_pow _ h3 uExp)) (teSA_pow _ h4 vExp)
  rw [← teEval_pow _ h3, ← teEval_pow _ h4, ← e1, ← e2, ← e3]
  rfl

/-- The prefactor identity of a large inner clock: the formal charge power, rational powers and
logarithm powers of the clocks are the sum over the logarithm choices of the ordinary prefactor times
the shift monomial times the flag evaluation of the unit prefactor. -/
theorem largePrefactor_eq {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (N : ℕ) (π : ℤ × ℤ × ℕ × ℕ) :
    formalCharge G ^ N * X.terminal.innerPower G π.1 * X.terminal.outerPower G π.2.1 *
        formalClockLog D (G.clockExpression 0) ^ π.2.2.1 *
        formalClockLog D (G.clockExpression 1) ^ π.2.2.2 =
      ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
        flagConstant m (fun t => largePrefactorOrd hmodel X G r0 N π γ δ (complexify t)) *
          flagMonomial m (largePrefactorShift hmodel X G r0 N π γ δ) *
          (additiveGeomPresentation hmodel X G).flagEvaluation
            (largePrefactorUnit hmodel X G r0 π (logChoiceUnitCount γ) (logChoiceUnitCount δ)) := by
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
  have key : ∀ (A : FlagArray m n b) {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
      (f : ι₁ → FlagArray m n b) (g : ι₂ → FlagArray m n b),
      A * (∑ γ', f γ') * (∑ δ', g δ') = ∑ γ', ∑ δ', A * f γ' * g δ' := by
    intro A ι₁ ι₂ _ _ f g
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ' _ => ?_
    rw [mul_assoc]
  rw [formalCharge_eq hmodel G hc, innerPower_eq hmodel X G hc, outerPower_eq hmodel X G,
    innerLog_eq hmodel X G hc, outerLog_eq hmodel X G, formalLog_pow, formalLog_pow, key]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  rw [geom_ev_largePrefactorUnit, mul_pow, teMono_pow, ← teConst_pow hC]
  have hpo : (fun t : Space n => largePrefactorOrd hmodel X G r0 N π γ δ (complexify t)) =
      fun t => Complex.exp (-(chartClock1Ord G (complexify t) - chartClock0Ord G (complexify t))) ^ N *
        Complex.exp ((((π.1 : ℝ) / X.denominator : ℝ) : ℂ) *
          ((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℂ) +
            (additiveChartExtension G).background (complexify t) (primaryLead (G.primary r0)))) *
        Complex.exp ((((π.2.1 : ℝ) / X.denominator : ℝ) : ℂ) *
          ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
            (additiveChartExtension G).background (complexify t) (additiveOuterLeadNode hmodel G))) *
        (∏ s, logChoiceOrd (additiveChartExtension G) (primaryLead (G.primary r0)) (complexify t) (γ s)) *
        (∏ s, logChoiceOrd (additiveChartExtension G) (additiveOuterLeadNode hmodel G) (complexify t)
          (δ s)) := by
    funext t
    unfold largePrefactorOrd
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hsplit : flagConstant (b := b) m
      (fun t : Space n => largePrefactorOrd hmodel X G r0 N π γ δ (complexify t)) =
      flagConstant m (fun t : Space n =>
          Complex.exp (-(chartClock1Ord G (complexify t) - chartClock0Ord G (complexify t))) ^ N) *
        flagConstant m (fun t => Complex.exp ((((π.1 : ℝ) / X.denominator : ℝ) : ℂ) *
          ((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℂ) +
            (additiveChartExtension G).background (complexify t) (primaryLead (G.primary r0))))) *
        flagConstant m (fun t => Complex.exp ((((π.2.1 : ℝ) / X.denominator : ℝ) : ℂ) *
          ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
            (additiveChartExtension G).background (complexify t) (additiveOuterLeadNode hmodel G)))) *
        flagConstant m (fun t =>
          ∏ s, logChoiceOrd (additiveChartExtension G) (primaryLead (G.primary r0)) (complexify t) (γ s)) *
        flagConstant m (fun t => ∏ s, logChoiceOrd (additiveChartExtension G)
          (additiveOuterLeadNode hmodel G) (complexify t) (δ s)) := by
    rw [hpo, teConst_mul, teConst_mul, teConst_mul, teConst_mul]
    all_goals first
      | exact hL _ γ | exact hL _ δ | exact hcl _ _ _ | exact hC.pow N
      | exact (hC.pow N).mul (hcl _ _ _) | exact ((hC.pow N).mul (hcl _ _ _)).mul (hcl _ _ _)
      | exact (((hC.pow N).mul (hcl _ _ _)).mul (hcl _ _ _)).mul (hL _ γ)
  rw [hsplit]
  have hsh : largePrefactorShift hmodel X G r0 N π γ δ =
      (N : ℝ) • chargeBaseShift hmodel G +
        -(((π.1 : ℝ) / X.denominator) • F.coefficient (primaryLead (G.primary r0))) +
        -(((π.2.1 : ℝ) / X.denominator) • F.coefficient (additiveOuterLeadNode hmodel G)) +
        ∑ t, logChoiceShift F (primaryLead (G.primary r0)) (γ t) +
        ∑ t, logChoiceShift F (additiveOuterLeadNode hmodel G) (δ t) := by
    unfold largePrefactorShift
    abel
  rw [hsh, ← teMono_mul, ← teMono_mul, ← teMono_mul, ← teMono_mul]
  ring

end Large

end Hilbert16.AdditiveA
