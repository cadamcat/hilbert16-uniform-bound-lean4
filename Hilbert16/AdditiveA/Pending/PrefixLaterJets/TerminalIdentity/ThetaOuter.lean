import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.EvalBasics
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
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The flag evaluation of the unit part of the outer clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A background coordinate is real-analytic at the base point. -/
private theorem analyticAt_background_coord (j : Fin m) :
    AnalyticAt ℝ (fun t : Space n => D.background t j) b :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).analyticAt _).comp
    (D.background_analytic b D.ordinary_contains)

/-- The complex constant `exp (g t)` is analytic at the base point when `g` is. -/
private theorem analyticAt_ofReal_exp {g : Space n → ℝ} (hg : AnalyticAt ℝ g b) :
    AnalyticAt ℝ (fun t : Space n => ((Real.exp (g t) : ℝ) : ℂ)) b :=
  (Complex.ofRealCLM.analyticAt _).comp hg.rexp'

/-- Product of two constant arrays of analytic ordinary functions. -/
private theorem flagConstant_mul_eq (g₁ g₂ : Space n → ℂ) (h₁ : AnalyticAt ℝ g₁ b)
    (h₂ : AnalyticAt ℝ g₂ b) :
    flagConstant (b := b) m g₁ * flagConstant (b := b) m g₂ =
      flagConstant (b := b) m (fun t => g₁ t * g₂ t) :=
  (teConst_mul h₁ h₂).symm

/-- The exponent of the block-zero slot at index `u` is the block exponent. -/
private theorem geomExponent_slotBlock_zero (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (u : Fin m) :
    additiveGeomExponent hmodel X G (slotBlock 0 u) = additiveGeomBlockExp hmodel X G 0 u := by
  have hv : (slotBlock 0 u).val - 5 = u.val := by simp [slotBlock]
  have hlt : ¬ (slotBlock 0 u).val < 5 := by simp [slotBlock]
  have hdiv : ((slotBlock 0 u).val - 5) / m = 0 := by
    rw [hv]; exact Nat.div_eq_of_lt u.isLt
  have hmod : ((slotBlock 0 u).val - 5) % m = u.val := by
    rw [hv]; exact Nat.mod_eq_of_lt u.isLt
  unfold additiveGeomExponent
  rw [dif_neg hlt, hdiv]
  exact congrArg (additiveGeomBlockExp hmodel X G 0) (Fin.ext hmod)

/-- The factor of the block-zero slot at index `u` is the block factor. -/
private theorem geomFactor_slotBlock_zero (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (u : Fin m) :
    additiveGeomFactor hmodel X G (slotBlock 0 u) = additiveGeomBlockFactor hmodel X G 0 u := by
  have hv : (slotBlock 0 u).val - 5 = u.val := by simp [slotBlock]
  have hlt : ¬ (slotBlock 0 u).val < 5 := by simp [slotBlock]
  have hdiv : ((slotBlock 0 u).val - 5) / m = 0 := by
    rw [hv]; exact Nat.div_eq_of_lt u.isLt
  have hmod : ((slotBlock 0 u).val - 5) % m = u.val := by
    rw [hv]; exact Nat.mod_eq_of_lt u.isLt
  unfold additiveGeomFactor
  rw [dif_neg hlt, hdiv]
  exact congrArg (additiveGeomBlockFactor hmodel X G 0) (Fin.ext hmod)

/-- The exponent of the scalar slot `Z_i⁻¹` is the leading flag vector. -/
private theorem geomExponent_slotZiInv (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    additiveGeomExponent hmodel X G (slotZiInv m) =
      F.coefficient (additiveOuterLeadNode hmodel G) := by
  have h5 : (slotZiInv m).val < 5 := by simp [slotZiInv]
  unfold additiveGeomExponent
  rw [dif_pos h5]
  rfl

/-- The factor of the scalar slot `Z_i⁻¹` is the inverse leading shift over the leading coefficient. -/
private theorem geomFactor_slotZiInv (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    additiveGeomFactor hmodel X G (slotZiInv m) = fun w =>
      Complex.exp (-(additiveChartExtension G).background w (additiveOuterLeadNode hmodel G)) /
        (additiveOuterLeadCoeff hmodel G : ℂ) := by
  have h5 : (slotZiInv m).val < 5 := by simp [slotZiInv]
  unfold additiveGeomFactor
  rw [dif_pos h5]
  rfl

/-- The block-zero exponent under the membership condition. -/
private theorem geomBlockExp_zero_of (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {u : Fin m}
    (hc : additiveOuterLeadNode hmodel G < u ∧
      (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0) :
    additiveGeomBlockExp hmodel X G 0 u =
      F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient u := by
  unfold additiveGeomBlockExp
  dsimp only
  simp [hc]

/-- The block-zero factor under the membership condition. -/
private theorem geomBlockFactor_zero_of (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {u : Fin m}
    (hc : additiveOuterLeadNode hmodel G < u ∧
      (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0) :
    additiveGeomBlockFactor hmodel X G 0 u = fun w =>
      Complex.exp ((additiveChartExtension G).background w u -
        (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G)) := by
  unfold additiveGeomBlockFactor
  dsimp only
  simp [hc]

/-- A term `if p then c * y_t else 0` of the small arguments is small-analytic. -/
private theorem sa_ite_slot {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) (p : Prop) [Decidable p] (c : ℂ) (t : Fin P.count) :
    P.SmallAnalytic (fun y => if p then c * y.1 t else 0) := by
  by_cases h : p
  · simp only [if_pos h]
    exact teSA_mul P (teSA_const P c) (teSA_coord P t)
  · simp only [if_neg h]
    exact teSA_const P 0

/-- The flag evaluation of a block-zero slot under the membership condition. -/
private theorem flagEval_slot0_term (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {u : Fin m} (c : ℂ)
    (hc : additiveOuterLeadNode hmodel G < u ∧
      (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0) :
    (additiveGeomPresentation hmodel X G).flagEvaluation (fun y => c * y.1 (slotBlock 0 u)) =
      flagConstant (b := b) m (fun _ => c) *
        (flagMonomial (b := b) m
          (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient u) *
          flagConstant (b := b) m (fun s => ((Real.exp (D.background s u -
            D.background s (additiveOuterLeadNode hmodel G)) : ℝ) : ℂ))) := by
  have h := (additiveGeomPresentation hmodel X G).flagEvaluation_mul
    (teSA_const _ c) (teSA_coord _ (slotBlock 0 u))
  rw [teEval_const, FlagPresentation.flagEvaluation_coordinate] at h
  have hexp : (additiveGeomPresentation hmodel X G).exponent (slotBlock 0 u) =
      F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient u := by
    show additiveGeomExponent hmodel X G (slotBlock 0 u) = _
    rw [geomExponent_slotBlock_zero, geomBlockExp_zero_of hmodel X G hc]
  have hfac : flagConstant (b := b) m (fun s =>
      (additiveGeomPresentation hmodel X G).factor (slotBlock 0 u) (complexify s)) =
      flagConstant (b := b) m (fun s => ((Real.exp (D.background s u -
        D.background s (additiveOuterLeadNode hmodel G)) : ℝ) : ℂ)) := by
    apply teConst_congr
    filter_upwards [Metric.ball_mem_nhds b (additiveChartExtension G).radius_positive]
      with s hs
    show additiveGeomFactor hmodel X G (slotBlock 0 u) (complexify s) = _
    rw [geomFactor_slotBlock_zero, geomBlockFactor_zero_of hmodel X G hc]
    show Complex.exp ((additiveChartExtension G).background (complexify s) u -
      (additiveChartExtension G).background (complexify s) (additiveOuterLeadNode hmodel G)) = _
    rw [(additiveChartExtension G).real_agreement s hs u,
      (additiveChartExtension G).real_agreement s hs (additiveOuterLeadNode hmodel G),
      ← Complex.ofReal_sub, ← Complex.ofReal_exp]
  rw [h, hexp, hfac]

/-- The ordinary clock of the outer chart is the ordinary part of its primary combination. -/
private theorem flagConstant_ordinary_congr (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) :
    flagConstant (b := b) m (fun t => chartClock1Ord G (complexify t)) =
      flagConstant (b := b) m
        (fun t => ((G.primary (additiveOuterPrimaryIndex hmodel G)).ordinary.value t : ℂ)) := by
  apply teConst_congr
  filter_upwards [Metric.ball_mem_nhds b (additiveChartExtension G).radius_positive]
    with s hs
  rw [chartClock1Ord_real_agreement G s hs, additiveMap_clockExpression_one hmodel G]
  rfl

/-- The flag evaluation of the outer scalar slot times the outer ordinary clock. -/
private theorem flagEval_ordinary_slotZi (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    (additiveGeomPresentation hmodel X G).flagEvaluation
        (fun y => chartClock1Ord G y.2 * y.1 (slotZiInv m)) =
      flagConstant (b := b) m
          (fun t => ((G.primary (additiveOuterPrimaryIndex hmodel G)).ordinary.value t : ℂ)) *
        (flagConstant (b := b) m (fun _ =>
            (((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient
              (additiveOuterLeadNode hmodel G))⁻¹ : ℂ)) *
          flagMonomial (b := b) m (F.coefficient (additiveOuterLeadNode hmodel G)) *
          flagConstant (b := b) m (fun t => ((Real.exp
            (-D.background t (additiveOuterLeadNode hmodel G)) : ℝ) : ℂ))) := by
  have hV : IsOpen (additiveChartData G).clock1.domain := (additiveChartData G).clock1.domain_open
  have hb : complexify b ∈ (additiveChartData G).clock1.domain :=
    (additiveChartData G).clock1.ball_domain b
      (Metric.mem_ball_self (additiveChartExtension G).radius_positive)
  have hsa : (additiveGeomPresentation hmodel X G).SmallAnalytic
      (fun y => chartClock1Ord G y.2) :=
    teSA_ordinary _ (chartClock1Ord G) hV hb (additiveChartData G).clock1.analytic
  have h := (additiveGeomPresentation hmodel X G).flagEvaluation_mul hsa
    (teSA_coord _ (slotZiInv m))
  rw [teEval_ordinary _ (chartClock1Ord G), FlagPresentation.flagEvaluation_coordinate] at h
  have hfac : flagConstant (b := b) m (fun s =>
      (additiveGeomPresentation hmodel X G).factor (slotZiInv m) (complexify s)) =
      flagConstant (b := b) m (fun _ =>
            (((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient
              (additiveOuterLeadNode hmodel G))⁻¹ : ℂ)) *
        flagConstant (b := b) m (fun t => ((Real.exp
          (-D.background t (additiveOuterLeadNode hmodel G)) : ℝ) : ℂ)) := by
    have hneg : AnalyticAt ℝ (fun t : Space n => -D.background t (additiveOuterLeadNode hmodel G)) b :=
      (analyticAt_background_coord (D := D) (additiveOuterLeadNode hmodel G)).neg
    rw [flagConstant_mul_eq _ _ analyticAt_const (analyticAt_ofReal_exp hneg)]
    apply teConst_congr
    filter_upwards [Metric.ball_mem_nhds b (additiveChartExtension G).radius_positive]
      with s hs
    show additiveGeomFactor hmodel X G (slotZiInv m) (complexify s) = _
    rw [geomFactor_slotZiInv]
    show Complex.exp (-(additiveChartExtension G).background (complexify s)
      (additiveOuterLeadNode hmodel G)) / (additiveOuterLeadCoeff hmodel G : ℂ) = _
    rw [(additiveChartExtension G).real_agreement s hs (additiveOuterLeadNode hmodel G),
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, div_eq_inv_mul]
    rfl
  have hexp : (additiveGeomPresentation hmodel X G).exponent (slotZiInv m) =
      F.coefficient (additiveOuterLeadNode hmodel G) := geomExponent_slotZiInv hmodel X G
  rw [h, hexp, hfac, flagConstant_ordinary_congr hmodel G]
  ring

/-- The formal term of index `j` of the primary unit part, multiplied by the formal inverse of the
leading term, is the monomial of the difference of flag vectors times the background factors. -/
private theorem formal_term_eq (c : Space m) (i j : Fin m) :
    flagConstant (b := b) m (fun _ => ((c j : ℝ) : ℂ)) * formalScale D j *
      (flagConstant (b := b) m (fun _ => ((c i)⁻¹ : ℂ)) *
        flagMonomial (b := b) m (F.coefficient i) *
        flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ))) =
    flagConstant (b := b) m (fun _ => ((c j / c i : ℝ) : ℂ)) *
      (flagMonomial (b := b) m (F.coefficient i - F.coefficient j) *
        flagConstant (b := b) m
          (fun t => ((Real.exp (D.background t j - D.background t i) : ℝ) : ℂ))) := by
  have hJ := analyticAt_ofReal_exp (analyticAt_background_coord (D := D) j)
  have hneg : AnalyticAt ℝ (fun t : Space n => -D.background t i) b :=
    (analyticAt_background_coord (D := D) i).neg
  have hI := analyticAt_ofReal_exp hneg
  have hJI : AnalyticAt ℝ (fun t : Space n => D.background t j - D.background t i) b :=
    (analyticAt_background_coord (D := D) j).sub (analyticAt_background_coord (D := D) i)
  have hD := analyticAt_ofReal_exp hJI
  have hcJ : AnalyticAt ℝ (fun t : Space n =>
      ((c j : ℝ) : ℂ) * ((Real.exp (D.background t j) : ℝ) : ℂ)) b :=
    analyticAt_const.mul hJ
  have hκI : AnalyticAt ℝ (fun t : Space n =>
      ((c i)⁻¹ : ℂ) * ((Real.exp (-D.background t i) : ℝ) : ℂ)) b :=
    analyticAt_const.mul hI
  have hfun : (fun t : Space n => (((c j : ℝ) : ℂ) * ((Real.exp (D.background t j) : ℝ) : ℂ)) *
      (((c i)⁻¹ : ℂ) * ((Real.exp (-D.background t i) : ℝ) : ℂ))) =
      (fun t : Space n => ((c j / c i : ℝ) : ℂ) *
        ((Real.exp (D.background t j - D.background t i) : ℝ) : ℂ)) := by
    funext t
    rw [sub_eq_add_neg, Real.exp_add]
    push_cast
    ring
  unfold formalScale
  calc _ = (flagConstant (b := b) m (fun _ => ((c j : ℝ) : ℂ)) *
          flagConstant (b := b) m (fun t => ((Real.exp (D.background t j) : ℝ) : ℂ))) *
        (flagConstant (b := b) m (fun _ => ((c i)⁻¹ : ℂ)) *
          flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ))) *
        (flagMonomial (b := b) m (-(F.coefficient j)) *
          flagMonomial (b := b) m (F.coefficient i)) := by
        ring
    _ = flagConstant (b := b) m (fun t => ((c j : ℝ) : ℂ) *
          ((Real.exp (D.background t j) : ℝ) : ℂ)) *
        flagConstant (b := b) m (fun t => ((c i)⁻¹ : ℂ) *
          ((Real.exp (-D.background t i) : ℝ) : ℂ)) *
        flagMonomial (b := b) m (F.coefficient i - F.coefficient j) := by
        rw [flagConstant_mul_eq _ _ analyticAt_const hJ,
          flagConstant_mul_eq _ _ analyticAt_const hI, teMono_mul, neg_add_eq_sub]
    _ = flagConstant (b := b) m (fun t => ((c j / c i : ℝ) : ℂ) *
          ((Real.exp (D.background t j - D.background t i) : ℝ) : ℂ)) *
        flagMonomial (b := b) m (F.coefficient i - F.coefficient j) := by
        rw [flagConstant_mul_eq _ _ hcJ hκI, hfun]
    _ = flagConstant (b := b) m (fun _ => ((c j / c i : ℝ) : ℂ)) *
          (flagMonomial (b := b) m (F.coefficient i - F.coefficient j) *
            flagConstant (b := b) m
              (fun t => ((Real.exp (D.background t j - D.background t i) : ℝ) : ℂ))) := by
        rw [← flagConstant_mul_eq _ _ analyticAt_const hD]
        ring

/-- The diagonal term is the unit. -/
private theorem formal_term_diag (c : Space m) (i : Fin m) (hc : c i ≠ 0) :
    flagConstant (b := b) m (fun _ => ((c i : ℝ) : ℂ)) * formalScale D i *
      (flagConstant (b := b) m (fun _ => ((c i)⁻¹ : ℂ)) *
        flagMonomial (b := b) m (F.coefficient i) *
        flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ))) = 1 := by
  rw [formal_term_eq]
  simp [div_self hc, teConst_one, teMono_zero]

/-- The flag evaluation of one block-zero summand of the unit part, with the membership condition
represented by an `if`. -/
private theorem flagEval_slot_sum_term (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (u : Fin m) :
    (additiveGeomPresentation hmodel X G).flagEvaluation (fun y =>
        if additiveOuterLeadNode hmodel G < u ∧
            (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0 then
          (((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u /
            additiveOuterLeadCoeff hmodel G : ℝ) : ℂ) * y.1 (slotBlock 0 u)
        else 0) =
      if additiveOuterLeadNode hmodel G < u ∧
          (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0 then
        flagConstant (b := b) m (fun _ =>
            ((((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u /
              additiveOuterLeadCoeff hmodel G : ℝ)) : ℂ)) *
          (flagMonomial (b := b) m
            (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient u) *
            flagConstant (b := b) m (fun s => ((Real.exp (D.background s u -
              D.background s (additiveOuterLeadNode hmodel G)) : ℝ) : ℂ)))
      else 0 := by
  by_cases hc : additiveOuterLeadNode hmodel G < u ∧
      (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0
  · simp only [if_pos hc]
    exact flagEval_slot0_term hmodel X G _ hc
  · simp only [if_neg hc]
    exact teEval_zero _

/-- The flag evaluation of the unit part `θ_Q` of the outer clock in the geometric presentation is the
formal unit part `Θ` of the outer primary combination: `c Z_i (1 + Θ) = ∑ c_u Z_u + o`.

Proof sketch. Write `P := additiveGeomPresentation hmodel X G`, `P1 := G.primary (additiveOuterPrimaryIndex
hmodel G)`, `i := additiveOuterLeadNode hmodel G = primaryLead P1` (`ChargeChart.lean:82`, by definition),
`A0 := additiveOuterLeadCoeff hmodel G = P1.coefficient i`, `β := D.background`, `o := P1.ordinary.value`.
Left side (`additiveThetaQ`, `PrefixShiftsBase.lean:1490`): `teEval_sum`, `flagEvaluation_mul`,
`teEval_const`, `teEval_ordinary` and `flagEvaluation_coordinate` (`OneRateLayers/Pending/
FlagEvaluationCoordinate.lean:176`) give `∑_{u, i < u ∧ c_u ≠ 0} const (c_u / A0) * monomial (F_i - F_u) *
const (exp (β_u - β_i)) + const (o) * monomial F_i * const (exp (-β_i) / A0)`, using the slot data
`P.exponent (slotBlock 0 u) = F_i - F_u`, `P.factor (slotBlock 0 u) w = exp (E.background w u -
E.background w i)` under the condition, `P.exponent (slotZiInv m) = F_i`, `P.factor (slotZiInv m) w =
exp (-E.background w i) / A0` (unfold `additiveGeomExponent`, `additiveGeomFactor`, `slotBlock`,
`slotZiInv`: `(5 + 0 * m + u - 5) / m = 0`, `% m = u`), with `E.real_agreement` (`E := additiveChartExtension
G`) and `chartClock1Ord_real_agreement` (`PrefixShiftsBase.lean:801`, `G.clockExpression 1 = .primary _` by
`additiveMap_clockExpression_one`) turning the factor germs into germs of real functions on the ball
`Metric.ball b E.radius` (`teConst_congr`). Right side: `primaryUnitPart D P1 = primaryFormal D P1 *
primaryLeadInverse D P1 - 1` (`TerminalArray.lean:69–93`), `formalScale D j = monomial (-F_j) * const (exp
β_j)` (`FlagExtraction.lean:58`); expand with `Finset.sum_mul`, `teMono_mul`, `teConst_mul`. The term
`j = i` is `1` (`c_i / c_i = 1`, monomial `0`, `exp 0`), the terms `j < i` vanish
(`(Classical.choose_spec P1.positive_leading).2`), the terms `j > i` with `c_j = 0` vanish
(`teConst_zero`); the rest match the block slots. Source: `06-additive.tex:1185–1196`. -/
theorem flagEvaluation_additiveThetaQ (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    (additiveGeomPresentation hmodel X G).flagEvaluation (additiveThetaQ hmodel G) =
      primaryUnitPart D (G.primary (additiveOuterPrimaryIndex hmodel G)) := by
  have hV : IsOpen (additiveChartData G).clock1.domain :=
    (additiveChartData G).clock1.domain_open
  have hb : complexify b ∈ (additiveChartData G).clock1.domain :=
    (additiveChartData G).clock1.ball_domain b
      (Metric.mem_ball_self (additiveChartExtension G).radius_positive)
  have hsplit : additiveThetaQ hmodel G = fun y =>
      (∑ u : Fin m, if additiveOuterLeadNode hmodel G < u ∧
          (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0 then
        (((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u /
          additiveOuterLeadCoeff hmodel G : ℝ) : ℂ) * y.1 (slotBlock 0 u) else 0) +
      chartClock1Ord G y.2 * y.1 (slotZiInv m) := by
    funext y
    rfl
  have hterm : ∀ j : Fin m,
      flagConstant (b := b) m (fun _ =>
          (((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient j : ℝ) : ℂ)) *
        formalScale D j *
        (flagConstant (b := b) m (fun _ =>
            ((((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient
              (additiveOuterLeadNode hmodel G))⁻¹ : ℂ))) *
          flagMonomial (b := b) m (F.coefficient (additiveOuterLeadNode hmodel G)) *
          flagConstant (b := b) m (fun t => ((Real.exp
            (-D.background t (additiveOuterLeadNode hmodel G)) : ℝ) : ℂ))) =
      (if additiveOuterLeadNode hmodel G < j ∧
          (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient j ≠ 0 then
        flagConstant (b := b) m (fun _ =>
            ((((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient j /
              additiveOuterLeadCoeff hmodel G : ℝ)) : ℂ)) *
          (flagMonomial (b := b) m
            (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient j) *
            flagConstant (b := b) m (fun s => ((Real.exp (D.background s j -
              D.background s (additiveOuterLeadNode hmodel G)) : ℝ) : ℂ)))
      else 0) + (if j = additiveOuterLeadNode hmodel G then 1 else 0) := by
    intro j
    by_cases hcond : additiveOuterLeadNode hmodel G < j ∧
        (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient j ≠ 0
    · have hji : j ≠ additiveOuterLeadNode hmodel G := hcond.1.ne'
      rw [if_pos hcond, if_neg hji, add_zero]
      exact formal_term_eq (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient
        (additiveOuterLeadNode hmodel G) j
    · by_cases hji : j = additiveOuterLeadNode hmodel G
      · rw [if_neg hcond, if_pos hji, zero_add, hji]
        exact formal_term_diag (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient
          (additiveOuterLeadNode hmodel G) (additiveOuterLeadCoeff_pos hmodel G).ne'
      · have hc0 : (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient j = 0 := by
          rcases lt_or_gt_of_ne hji with h | h
          · exact (Classical.choose_spec
              (G.primary (additiveOuterPrimaryIndex hmodel G)).positive_leading).2 j h
          · by_contra hne
            exact hcond ⟨h, hne⟩
        rw [if_neg hcond, if_neg hji, zero_add, hc0]
        simp [teConst_zero]
  have hδ : ∑ j : Fin m, (if j = additiveOuterLeadNode hmodel G then
      (1 : FlagArray m n b) else 0) = 1 := by
    simp
  rw [hsplit, FlagPresentation.flagEvaluation_add]
  case hf => exact teSA_sum _ _ (fun u _ => sa_ite_slot _ _ _ _)
  case hg =>
    exact teSA_mul _ (teSA_ordinary _ _ hV hb (additiveChartData G).clock1.analytic)
      (teSA_coord _ _)
  rw [teEval_sum]
  case hf => exact fun u _ => sa_ite_slot _ _ _ _
  rw [Finset.sum_congr rfl fun u _ => flagEval_slot_sum_term hmodel X G u,
    flagEval_ordinary_slotZi hmodel X G]
  change _ = ((∑ j : Fin m, flagConstant (b := b) m (fun _ =>
          (((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient j : ℝ) : ℂ)) *
        formalScale D j) +
      flagConstant (b := b) m (fun t =>
          ((((G.primary (additiveOuterPrimaryIndex hmodel G)).ordinary.value t : ℝ)) : ℂ))) *
      (flagConstant (b := b) m (fun _ =>
          ((((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient
            (additiveOuterLeadNode hmodel G))⁻¹ : ℂ))) *
        flagMonomial (b := b) m (F.coefficient (additiveOuterLeadNode hmodel G)) *
        flagConstant (b := b) m (fun t => ((Real.exp
          (-D.background t (additiveOuterLeadNode hmodel G)) : ℝ) : ℂ))) - 1
  rw [add_mul, Finset.sum_mul, Finset.sum_congr rfl fun j _ => hterm j,
    Finset.sum_add_distrib, hδ]
  ring

end Hilbert16.AdditiveA
