import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.EvalBasics
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.GeomFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.GeomRoom
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.LargeFormal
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
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.Retest.ArrayAlgebra
/-!
# Generators of a large inner clock as flag evaluations

The seven small generators of the terminal data of a large inner clock (`largeGenerator`,
`TerminalArray.lean`) are the flag evaluations of the generator functions of the geometric
presentation: the five analytic small arguments and the two inverse rational clock powers.
Source: `06-additive.tex:1211–1252`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

theorem teConst_sub_const (c₁ c₂ : ℂ) :
    flagConstant (b := b) m (fun _ => c₁) - flagConstant (b := b) m (fun _ => c₂) =
      flagConstant (b := b) m (fun _ => c₁ - c₂) := by
  rw [sub_eq_iff_eq_add, ← teConst_add analyticAt_const analyticAt_const]
  congr 1
  funext t
  ring

theorem teEval_sub {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    {E : FlagChartExtension C} (P : FlagPresentation E) {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) :
    P.flagEvaluation (fun y => f y - g y) = P.flagEvaluation f - P.flagEvaluation g := by
  have hfg : P.SmallAnalytic (fun y => f y - g y) := by
    obtain ⟨ρ, V, hρ, hV, hb, hf', hg'⟩ := teSA_join P hf hg
    exact ⟨ρ, V, hρ, hV, hb, fun y hy => (hf' y hy).sub (hg' y hy)⟩
  have h := P.flagEvaluation_add hfg hg
  rw [eq_sub_iff_add_eq, ← h]
  congr 1
  funext y
  ring

section Large

variable (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
  (G : PrimitiveFlagMap model D)

/-- The generator functions of a large inner clock on the geometric presentation: the analytic small
arguments `0, 3, 4, 5, 6` and the inverse rational powers `Q^{-1/d}`, `q^{-1/d}`. -/
def additiveLargeGenFun : Fin 7 → (Fin (5 + 6 * m) → ℂ) × ComplexSpace n → ℂ :=
  ![fun y => additiveSmallArgs hmodel X G y 0,
    fun y => y.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y),
    fun y => y.1 (slotHq m) * unitPower (-1 / (X.denominator : ℝ)) (additiveThetaInner G y),
    fun y => additiveSmallArgs hmodel X G y 1,
    fun y => additiveSmallArgs hmodel X G y 2,
    fun y => additiveSmallArgs hmodel X G y 3,
    fun y => additiveSmallArgs hmodel X G y 4]

theorem geom_an_genFun (g : Fin 7) {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y ∈ additiveGeomRoom hmodel X G) : AnalyticAt ℂ (additiveLargeGenFun hmodel X G g) y := by
  fin_cases g
  · exact geom_an_smallArgs hmodel X G hy 0
  · exact (geom_an_coord _ y).mul (geom_an_unitQ hmodel X G hy _)
  · exact (geom_an_coord _ y).mul (geom_an_unitInner hmodel X G hy _)
  · exact geom_an_smallArgs hmodel X G hy 1
  · exact geom_an_smallArgs hmodel X G hy 2
  · exact geom_an_smallArgs hmodel X G hy 3
  · exact geom_an_smallArgs hmodel X G hy 4

/-! ### Small arguments of the slots -/

theorem geom_ev_slotHQ :
    (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 (slotHQ m)) =
      flagMonomial m ((1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G)) *
        flagConstant m (fun t => Complex.exp (-(1 / (X.denominator : ℂ)) *
          ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
            (additiveChartExtension G).background (complexify t) (additiveOuterLeadNode hmodel G)))) := by
  rw [geom_ev_slot, show slotHQ m = ⟨0, by omega⟩ from rfl, geomExp_scalar hmodel X G 0 (by norm_num),
    geomFactor_scalar hmodel X G 0 (by norm_num)]
  rfl

theorem geom_ev_slotHq {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) :
    (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 (slotHq m)) =
      flagMonomial m ((1 / (X.denominator : ℝ)) • F.coefficient (primaryLead (G.primary r0))) *
        flagConstant m (fun t => Complex.exp (-(1 / (X.denominator : ℂ)) *
          ((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℂ) +
            (additiveChartExtension G).background (complexify t) (primaryLead (G.primary r0))))) := by
  rw [geom_ev_slot, show slotHq m = ⟨2, by omega⟩ from rfl, geomExp_scalar hmodel X G 2 (by norm_num),
    geomFactor_scalar hmodel X G 2 (by norm_num)]
  simp only [additiveGeomScalarExp, additiveGeomScalarFactor, hc]

theorem geom_ev_slotRho {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) :
    (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 (slotRho m)) =
      flagMonomial m ((1 / (X.denominator : ℝ)) • (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0)))) *
        flagConstant m (fun t => Complex.exp ((1 / (X.denominator : ℂ)) *
          (((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) -
              Real.log (additiveOuterLeadCoeff hmodel G) : ℝ) : ℂ) +
            (additiveChartExtension G).background (complexify t) (primaryLead (G.primary r0)) -
            (additiveChartExtension G).background (complexify t) (additiveOuterLeadNode hmodel G)))) := by
  rw [geom_ev_slot, show slotRho m = ⟨4, by omega⟩ from rfl, geomExp_scalar hmodel X G 4 (by norm_num),
    geomFactor_scalar hmodel X G 4 (by norm_num)]
  simp only [additiveGeomScalarExp, additiveGeomScalarFactor, hc]

theorem geom_ev_block_split (blk : Fin 6) (u : Fin m) (s₀ : Fin (5 + 6 * m))
    (hexp : additiveGeomExponent hmodel X G (slotBlock blk u) =
      additiveGeomExponent hmodel X G s₀ + -(F.coefficient u))
    (hfac : ∀ w, additiveGeomFactor hmodel X G (slotBlock blk u) w =
      additiveGeomFactor hmodel X G s₀ w * Complex.exp ((additiveChartExtension G).background w u))
    (hs₀ : AnalyticAt ℂ (additiveGeomFactor hmodel X G s₀) (complexify b)) :
    (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 (slotBlock blk u)) =
      (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 s₀) * formalScale D u := by
  rw [geom_ev_slot, geom_ev_slot, formalScale_eq G u, hexp, ← teMono_mul]
  have hsplit : flagConstant (b := b) m
      (fun s => additiveGeomFactor hmodel X G (slotBlock blk u) (complexify s)) =
      flagConstant m (fun s => additiveGeomFactor hmodel X G s₀ (complexify s)) *
        flagConstant m (fun s => Complex.exp ((additiveChartExtension G).background (complexify s) u)) := by
    rw [← teConst_mul (teAnalyticAt_comp_complexify hs₀) (chartExpBg_analyticAt G u)]
    congr 1
    funext s
    exact hfac _
  rw [hsplit]
  ring

private theorem geom_hbg (u : Fin m) :
    AnalyticAt ℂ (fun w => (additiveChartExtension G).background w u) (complexify b) :=
  (additiveChartExtension G).background_analytic u _ ((additiveChartExtension G).ball_domain b
    (Metric.mem_ball_self (additiveChartExtension G).radius_positive))

theorem geom_ev_block1 (u : Fin m) (hu : F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0) :
    (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 (slotBlock 1 u)) =
      (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 (slotHQ m)) *
        formalScale D u := by
  have h0 : slotHQ m = ⟨0, by omega⟩ := rfl
  apply geom_ev_block_split hmodel X G 1 u (slotHQ m)
  · rw [geomExp_block, h0, geomExp_scalar hmodel X G 0 (by norm_num)]
    simp [additiveGeomBlockExp, additiveGeomScalarExp, hu, sub_eq_add_neg]
  · intro w
    rw [geomFactor_block, h0, geomFactor_scalar hmodel X G 0 (by norm_num)]
    simp [additiveGeomBlockFactor, additiveGeomScalarFactor, hu, Complex.exp_add]
  · rw [h0, geomFactor_scalar hmodel X G 0 (by norm_num)]
    exact (analyticAt_const.mul (analyticAt_const.add (geom_hbg G _))).cexp

theorem geom_ev_block3 {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) (u : Fin m)
    (hu : F.coefficient (primaryLead (G.primary r0)) u ≠ 0) :
    (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 (slotBlock 3 u)) =
      (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 (slotHQ m)) *
        formalScale D u := by
  have h0 : slotHQ m = ⟨0, by omega⟩ := rfl
  apply geom_ev_block_split hmodel X G 3 u (slotHQ m)
  · rw [geomExp_block, h0, geomExp_scalar hmodel X G 0 (by norm_num)]
    simp [additiveGeomBlockExp, additiveGeomScalarExp, hu, hc, sub_eq_add_neg]
  · intro w
    rw [geomFactor_block, h0, geomFactor_scalar hmodel X G 0 (by norm_num)]
    simp [additiveGeomBlockFactor, additiveGeomScalarFactor, hu, hc, Complex.exp_add]
  · rw [h0, geomFactor_scalar hmodel X G 0 (by norm_num)]
    exact (analyticAt_const.mul (analyticAt_const.add (geom_hbg G _))).cexp

theorem geom_ev_block4 {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) (u : Fin m)
    (hu : F.coefficient (primaryLead (G.primary r0)) u ≠ 0) :
    (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 (slotBlock 4 u)) =
      (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 (slotHq m)) *
        formalScale D u := by
  have h0 : slotHq m = ⟨2, by omega⟩ := rfl
  apply geom_ev_block_split hmodel X G 4 u (slotHq m)
  · rw [geomExp_block, h0, geomExp_scalar hmodel X G 2 (by norm_num)]
    simp [additiveGeomBlockExp, additiveGeomScalarExp, hu, hc, sub_eq_add_neg]
  · intro w
    rw [geomFactor_block, h0, geomFactor_scalar hmodel X G 2 (by norm_num)]
    simp [additiveGeomBlockFactor, additiveGeomScalarFactor, hu, hc, Complex.exp_add]
  · rw [h0, geomFactor_scalar hmodel X G 2 (by norm_num)]
    simp only [additiveGeomScalarFactor, hc]
    exact (analyticAt_const.mul (analyticAt_const.add (geom_hbg G _))).cexp

theorem geom_ev_block5 {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) (u : Fin m)
    (hu : F.coefficient (additiveOuterLeadNode hmodel G) u -
      F.coefficient (primaryLead (G.primary r0)) u ≠ 0) :
    (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 (slotBlock 5 u)) =
      (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 (slotRho m)) *
        formalScale D u := by
  have h0 : slotRho m = ⟨4, by omega⟩ := rfl
  apply geom_ev_block_split hmodel X G 5 u (slotRho m)
  · rw [geomExp_block, h0, geomExp_scalar hmodel X G 4 (by norm_num)]
    simp [additiveGeomBlockExp, additiveGeomScalarExp, hu, hc] <;> abel
  · intro w
    rw [geomFactor_block, h0, geomFactor_scalar hmodel X G 4 (by norm_num)]
    simp [additiveGeomBlockFactor, additiveGeomScalarFactor, hu, hc, Complex.exp_add]
  · rw [h0, geomFactor_scalar hmodel X G 4 (by norm_num)]
    simp only [additiveGeomScalarFactor, hc]
    exact (analyticAt_const.mul ((analyticAt_const.add (geom_hbg G _)).sub (geom_hbg G _))).cexp

/-- The flag evaluation of a log-linear combination `y_{s₀} · U + ∑_u c_u y_{(blk, u)}` whose block
slots are the slot `s₀` times the formal scales. -/
theorem geom_ev_logLinear (s₀ : Fin (5 + 6 * m)) (blk : Fin 6) (c : Space m)
    {U : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n → ℂ}
    (hU : (additiveGeomPresentation hmodel X G).SmallAnalytic U)
    (hblk : ∀ u, c u ≠ 0 →
      (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 (slotBlock blk u)) =
        (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 s₀) * formalScale D u) :
    (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 s₀ * U y +
        ∑ u : Fin m, if c u ≠ 0 then ((c u : ℝ) : ℂ) * y.1 (slotBlock blk u) else 0) =
      (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 s₀) *
        ((additiveGeomPresentation hmodel X G).flagEvaluation U +
          ∑ j, flagConstant m (fun _ => (c j : ℂ)) * formalScale D j) := by
  classical
  set P := additiveGeomPresentation hmodel X G
  have hterm : ∀ u : Fin m, P.SmallAnalytic (fun y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n =>
      if c u ≠ 0 then ((c u : ℝ) : ℂ) * y.1 (slotBlock blk u) else 0) := by
    intro u
    split_ifs
    · exact teSA_mul P (teSA_const P _) (teSA_coord P _)
    · exact teSA_const P 0
  rw [P.flagEvaluation_add (teSA_mul P (teSA_coord P s₀) hU) (teSA_sum P _ fun u _ => hterm u),
    P.flagEvaluation_mul (teSA_coord P s₀) hU, teEval_sum P _ fun u _ => hterm u, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : c u ≠ 0
  · simp only [hu, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [P.flagEvaluation_mul (teSA_const P _) (teSA_coord P _), teEval_const, hblk u hu]
    ring
  · have hu0 : c u = 0 := not_ne_iff.mp hu
    simp only [hu0, ne_eq, not_true_eq_false, ↓reduceIte, Complex.ofReal_zero]
    rw [teEval_const, teConst_zero, zero_mul, mul_zero]

/-! ### The generators -/

private theorem geom_sa (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {f : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n → ℂ}
    (hf : ∀ y ∈ additiveGeomRoom hmodel X G, AnalyticAt ℂ f y) :
    (additiveGeomPresentation hmodel X G).SmallAnalytic f :=
  teSA_geom hmodel X G hf

private theorem geom_sa_logLinear (s₀ : Fin (5 + 6 * m)) (blk : Fin 6) (c : Space m)
    {U : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n → ℂ}
    (hU : (additiveGeomPresentation hmodel X G).SmallAnalytic U) :
    (additiveGeomPresentation hmodel X G).SmallAnalytic (fun y => y.1 s₀ * U y +
        ∑ u : Fin m, if c u ≠ 0 then ((c u : ℝ) : ℂ) * y.1 (slotBlock blk u) else 0) := by
  classical
  refine teSA_add (additiveGeomPresentation hmodel X G)
    (teSA_mul (additiveGeomPresentation hmodel X G)
      (teSA_coord (additiveGeomPresentation hmodel X G) s₀) hU)
    (teSA_sum (additiveGeomPresentation hmodel X G) _ fun u _ => ?_)
  split_ifs
  · exact teSA_mul (additiveGeomPresentation hmodel X G)
      (teSA_const (additiveGeomPresentation hmodel X G) _)
      (teSA_coord (additiveGeomPresentation hmodel X G) _)
  · exact teSA_const (additiveGeomPresentation hmodel X G) 0

theorem outerLog_eq' :
    formalClockLog D (G.clockExpression 1) =
      (additiveGeomPresentation hmodel X G).flagEvaluation (unitLogFactorQ hmodel G) +
        ∑ j, flagConstant m (fun _ => (F.coefficient (additiveOuterLeadNode hmodel G) j : ℂ)) *
          formalScale D j :=
  (outerLog_eq hmodel X G).trans (formalLog_eq_sum G _ _).symm

theorem innerLog_eq' {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) :
    formalClockLog D (G.clockExpression 0) =
      (additiveGeomPresentation hmodel X G).flagEvaluation (unitLogFactorInner G r0) +
        ∑ j, flagConstant m (fun _ => (F.coefficient (primaryLead (G.primary r0)) j : ℂ)) *
          formalScale D j :=
  (innerLog_eq hmodel X G hc).trans (formalLog_eq_sum G _ _).symm

private theorem geom_exp_mul_analyticAt (α c : ℂ) (u : Fin m) :
    AnalyticAt ℝ (fun t : Space n =>
      Complex.exp (α * (c + (additiveChartExtension G).background (complexify t) u))) b :=
  teAnalyticAt_comp_complexify
    (h := fun w => Complex.exp (α * (c + (additiveChartExtension G).background w u)))
    ((analyticAt_const.mul (analyticAt_const.add (geom_hbg G u))).cexp)

/-- `Q^{-1/d}` is the slot `Q^{-1/d}` times the unit power `(1 + θ_Q)^{-1/d}`. -/
theorem outerInv_eq :
    X.terminal.outerPower G (-1) =
      (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 (slotHQ m)) *
        (additiveGeomPresentation hmodel X G).flagEvaluation
          (fun y => unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y)) := by
  rw [outerPower_eq hmodel X G, geom_ev_slotHQ]
  simp only [Int.cast_neg, Int.cast_one]
  congr 2
  · congr 1
    funext j
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · congr 1
    funext t
    congr 1
    push_cast
    ring

/-- `q^{-1/d}` is the slot `q^{-1/d}` times the unit power `(1 + θ_q)^{-1/d}`. -/
theorem innerInv_eq {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) :
    X.terminal.innerPower G (-1) =
      (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 (slotHq m)) *
        (additiveGeomPresentation hmodel X G).flagEvaluation
          (fun y => unitPower (-1 / (X.denominator : ℝ)) (additiveThetaInner G y)) := by
  rw [innerPower_eq hmodel X G hc, geom_ev_slotHq hmodel X G hc]
  simp only [Int.cast_neg, Int.cast_one]
  congr 2
  · congr 1
    funext j
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · congr 1
    funext t
    congr 1
    push_cast
    ring

/-- `(q/Q)^{1/d}` is the ratio slot times the two unit powers. -/
theorem innerOuter_eq {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) :
    X.terminal.innerPower G 1 * X.terminal.outerPower G (-1) =
      (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => y.1 (slotRho m)) *
        (additiveGeomPresentation hmodel X G).flagEvaluation
          (fun y => unitPower (1 / (X.denominator : ℝ)) (additiveThetaInner G y)) *
        (additiveGeomPresentation hmodel X G).flagEvaluation
          (fun y => unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y)) := by
  rw [innerPower_eq hmodel X G hc, outerPower_eq hmodel X G, geom_ev_slotRho hmodel X G hc]
  simp only [Int.cast_neg, Int.cast_one]
  have hm : flagMonomial (b := b) m
        (-((1 / (X.denominator : ℝ)) • F.coefficient (primaryLead (G.primary r0)))) *
      flagMonomial m (-((-1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G))) =
      flagMonomial m ((1 / (X.denominator : ℝ)) • (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) := by
    rw [teMono_mul]
    congr 1
    funext j
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  have hcst : flagConstant (b := b) m (fun t => Complex.exp (((1 / (X.denominator : ℝ) : ℝ) : ℂ) *
        ((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℂ) +
          (additiveChartExtension G).background (complexify t) (primaryLead (G.primary r0))))) *
      flagConstant m (fun t => Complex.exp (((-1 / (X.denominator : ℝ) : ℝ) : ℂ) *
        ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          (additiveChartExtension G).background (complexify t) (additiveOuterLeadNode hmodel G)))) =
      flagConstant m (fun t => Complex.exp ((1 / (X.denominator : ℂ)) *
        (((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) -
            Real.log (additiveOuterLeadCoeff hmodel G) : ℝ) : ℂ) +
          (additiveChartExtension G).background (complexify t) (primaryLead (G.primary r0)) -
          (additiveChartExtension G).background (complexify t) (additiveOuterLeadNode hmodel G)))) := by
    rw [← teConst_mul (geom_exp_mul_analyticAt G _ _ _) (geom_exp_mul_analyticAt G _ _ _)]
    congr 1
    funext t
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hm, ← hcst]
  ring

theorem largeGenerator_eq {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (g : Fin 7) :
    X.terminal.largeGenerator G g =
      (additiveGeomPresentation hmodel X G).flagEvaluation (additiveLargeGenFun hmodel X G g) := by
  classical
  set P := additiveGeomPresentation hmodel X G
  have sQ : P.SmallAnalytic (fun y => unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y)) :=
    geom_sa hmodel X G fun _ hy => geom_an_unitQ hmodel X G hy _
  have sqp : P.SmallAnalytic (fun y => unitPower (1 / (X.denominator : ℝ)) (additiveThetaInner G y)) :=
    geom_sa hmodel X G fun _ hy => geom_an_unitInner hmodel X G hy _
  have sqm : P.SmallAnalytic (fun y => unitPower (-1 / (X.denominator : ℝ)) (additiveThetaInner G y)) :=
    geom_sa hmodel X G fun _ hy => geom_an_unitInner hmodel X G hy _
  have sLQ : P.SmallAnalytic (unitLogFactorQ hmodel G) :=
    geom_sa hmodel X G fun _ hy => geom_an_unitLogQ hmodel X G hy
  have sLq : P.SmallAnalytic (unitLogFactorInner G r0) :=
    geom_sa hmodel X G fun _ hy => geom_an_unitLogInner hmodel X G r0 hy
  fin_cases g
  · -- `(q/Q)^{1/d}`
    have hf : additiveLargeGenFun hmodel X G 0 = fun y => y.1 (slotRho m) *
        unitPower (1 / (X.denominator : ℝ)) (additiveThetaInner G y) *
        unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y) := by
      funext y
      show additiveSmallArgs hmodel X G y 0 = _
      simp only [additiveSmallArgs, hc]
      rfl
    show X.terminal.innerPower G 1 * X.terminal.outerPower G (-1) =
      P.flagEvaluation (additiveLargeGenFun hmodel X G 0)
    rw [hf, P.flagEvaluation_mul (teSA_mul P (teSA_coord P _) sqp) sQ,
      P.flagEvaluation_mul (teSA_coord P _) sqp, innerOuter_eq hmodel X G hc]
  · -- `Q^{-1/d}`
    show X.terminal.outerPower G (-1) = P.flagEvaluation (fun y => y.1 (slotHQ m) *
      unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y))
    rw [P.flagEvaluation_mul (teSA_coord P _) sQ, outerInv_eq hmodel X G]
  · -- `q^{-1/d}`
    show X.terminal.innerPower G (-1) = P.flagEvaluation (fun y => y.1 (slotHq m) *
      unitPower (-1 / (X.denominator : ℝ)) (additiveThetaInner G y))
    rw [P.flagEvaluation_mul (teSA_coord P _) sqm, innerInv_eq hmodel X G hc]
  · -- `(q/Q)^{1/d} log (Q/q)`
    have hf : additiveLargeGenFun hmodel X G 3 = fun y =>
        unitPower (1 / (X.denominator : ℝ)) (additiveThetaInner G y) *
        unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y) *
        (y.1 (slotRho m) * (unitLogFactorQ hmodel G y - unitLogFactorInner G r0 y) +
          ∑ u : Fin m, if (F.coefficient (additiveOuterLeadNode hmodel G) -
              F.coefficient (primaryLead (G.primary r0))) u ≠ 0 then
            (((F.coefficient (additiveOuterLeadNode hmodel G) -
              F.coefficient (primaryLead (G.primary r0))) u : ℝ) : ℂ) * y.1 (slotBlock 5 u) else 0) := by
      funext y
      show additiveSmallArgs hmodel X G y 1 = _
      simp only [additiveSmallArgs, hc, unitLogFactorQ, unitLogFactorInner]
      simp only [Matrix.cons_val_one, Matrix.head_cons, Pi.sub_apply]
      push_cast
      ring
    have sW : P.SmallAnalytic (fun y => unitLogFactorQ hmodel G y - unitLogFactorInner G r0 y) := by
      obtain ⟨ρ, V, hρ, hV, hb, h1, h2⟩ := teSA_join P sLQ sLq
      exact ⟨ρ, V, hρ, hV, hb, fun y hy => (h1 y hy).sub (h2 y hy)⟩
    show X.terminal.innerPower G 1 * X.terminal.outerPower G (-1) *
      (formalClockLog D (G.clockExpression 1) - formalClockLog D (G.clockExpression 0)) =
      P.flagEvaluation (additiveLargeGenFun hmodel X G 3)
    rw [hf, P.flagEvaluation_mul (teSA_mul P sqp sQ) (geom_sa_logLinear hmodel X G _ _ _ sW),
      P.flagEvaluation_mul sqp sQ,
      geom_ev_logLinear hmodel X G (slotRho m) 5 (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) sW (fun u hu => geom_ev_block5 hmodel X G hc u hu),
      teEval_sub P sLQ sLq, innerOuter_eq hmodel X G hc, outerLog_eq' hmodel X G,
      innerLog_eq' hmodel X G hc]
    have hsum : (∑ j, flagConstant (b := b) m
          (fun _ => (F.coefficient (additiveOuterLeadNode hmodel G) j : ℂ)) * formalScale D j) -
        ∑ j, flagConstant m (fun _ => (F.coefficient (primaryLead (G.primary r0)) j : ℂ)) *
          formalScale D j =
        ∑ j, flagConstant m (fun _ => (((F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) j : ℝ) : ℂ)) * formalScale D j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_mul, teConst_sub_const]
      congr 2
      funext t
      simp only [Pi.sub_apply, Complex.ofReal_sub]
    rw [← hsum]
    ring
  · -- `Q^{-1/d} log Q`
    have hf : additiveLargeGenFun hmodel X G 4 = fun y =>
        unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y) *
        (y.1 (slotHQ m) * unitLogFactorQ hmodel G y +
          ∑ u : Fin m, if F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0 then
            ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) * y.1 (slotBlock 1 u) else 0) := by
      funext y
      show additiveSmallArgs hmodel X G y 2 = _
      simp only [additiveSmallArgs, hc]
      rfl
    show X.terminal.outerPower G (-1) * formalClockLog D (G.clockExpression 1) =
      P.flagEvaluation (additiveLargeGenFun hmodel X G 4)
    rw [hf, P.flagEvaluation_mul sQ (geom_sa_logLinear hmodel X G _ _ _ sLQ),
      geom_ev_logLinear hmodel X G (slotHQ m) 1 _ sLQ (fun u hu => geom_ev_block1 hmodel X G u hu),
      outerInv_eq hmodel X G, outerLog_eq' hmodel X G]
    ring
  · -- `Q^{-1/d} log q`
    have hf : additiveLargeGenFun hmodel X G 5 = fun y =>
        unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y) *
        (y.1 (slotHQ m) * unitLogFactorInner G r0 y +
          ∑ u : Fin m, if F.coefficient (primaryLead (G.primary r0)) u ≠ 0 then
            ((F.coefficient (primaryLead (G.primary r0)) u : ℝ) : ℂ) * y.1 (slotBlock 3 u) else 0) := by
      funext y
      show additiveSmallArgs hmodel X G y 3 = _
      simp only [additiveSmallArgs, hc]
      rfl
    show X.terminal.outerPower G (-1) * formalClockLog D (G.clockExpression 0) =
      P.flagEvaluation (additiveLargeGenFun hmodel X G 5)
    rw [hf, P.flagEvaluation_mul sQ (geom_sa_logLinear hmodel X G _ _ _ sLq),
      geom_ev_logLinear hmodel X G (slotHQ m) 3 _ sLq (fun u hu => geom_ev_block3 hmodel X G hc u hu),
      outerInv_eq hmodel X G, innerLog_eq' hmodel X G hc]
    ring
  · -- `q^{-1/d} log q`
    have hf : additiveLargeGenFun hmodel X G 6 = fun y =>
        unitPower (-1 / (X.denominator : ℝ)) (additiveThetaInner G y) *
        (y.1 (slotHq m) * unitLogFactorInner G r0 y +
          ∑ u : Fin m, if F.coefficient (primaryLead (G.primary r0)) u ≠ 0 then
            ((F.coefficient (primaryLead (G.primary r0)) u : ℝ) : ℂ) * y.1 (slotBlock 4 u) else 0) := by
      funext y
      show additiveSmallArgs hmodel X G y 4 = _
      simp only [additiveSmallArgs, hc]
      rfl
    show X.terminal.innerPower G (-1) * formalClockLog D (G.clockExpression 0) =
      P.flagEvaluation (additiveLargeGenFun hmodel X G 6)
    rw [hf, P.flagEvaluation_mul sqm (geom_sa_logLinear hmodel X G _ _ _ sLq),
      geom_ev_logLinear hmodel X G (slotHq m) 4 _ sLq (fun u hu => geom_ev_block4 hmodel X G hc u hu),
      innerInv_eq hmodel X G hc, innerLog_eq' hmodel X G hc]
    ring

/-- Every formal monomial of a large inner clock, as a sum over the logarithm choices of ordinary
prefactor, shift monomial and flag evaluation of the unit prefactor times the generator functions. -/
theorem largeMonomial_eq {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (p : ℕ × (ℤ × ℤ × ℕ × ℕ) × (Fin 7 → ℕ)) :
    X.terminal.largeMonomial G p =
      ∑ γ : Fin p.2.1.2.2.1 → Option (Fin m), ∑ δ : Fin p.2.1.2.2.2 → Option (Fin m),
        flagConstant m (fun t => largePrefactorOrd hmodel X G r0 p.1 p.2.1 γ δ (complexify t)) *
          flagMonomial m (largePrefactorShift hmodel X G r0 p.1 p.2.1 γ δ) *
          (additiveGeomPresentation hmodel X G).flagEvaluation (fun y =>
            largePrefactorUnit hmodel X G r0 p.2.1 (logChoiceUnitCount γ) (logChoiceUnitCount δ) y *
              ∏ g, additiveLargeGenFun hmodel X G g y ^ p.2.2 g) := by
  classical
  set P := additiveGeomPresentation hmodel X G
  have sg : ∀ g, P.SmallAnalytic (additiveLargeGenFun hmodel X G g) :=
    fun g => geom_sa hmodel X G fun _ hy => geom_an_genFun hmodel X G g hy
  have sprod : P.SmallAnalytic (fun y => ∏ g, additiveLargeGenFun hmodel X G g y ^ p.2.2 g) :=
    teSA_prod P _ fun g _ => teSA_pow P (sg g) _
  have hgen : ∏ g, X.terminal.largeGenerator G g ^ p.2.2 g =
      P.flagEvaluation (fun y => ∏ g, additiveLargeGenFun hmodel X G g y ^ p.2.2 g) := by
    rw [teEval_prod P _ fun g _ => teSA_pow P (sg g) _]
    refine Finset.prod_congr rfl fun g _ => ?_
    rw [teEval_pow P (sg g), largeGenerator_eq hmodel X G hc g]
  unfold AdditiveATerminalData.largeMonomial
  rw [largePrefactor_eq hmodel X G hc, hgen, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [mul_assoc, ← P.flagEvaluation_mul (geom_sa hmodel X G fun _ hy =>
    geom_an_largePrefactorUnit hmodel X G r0 _ _ _ hy) sprod]

end Large

end Hilbert16.AdditiveA
