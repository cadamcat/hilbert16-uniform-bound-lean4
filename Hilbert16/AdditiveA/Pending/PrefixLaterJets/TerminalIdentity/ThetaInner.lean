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
import Hilbert16.OneRateLayers.Pending.FlagEvaluationOrdinary
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The flag evaluation of the unit part of a primary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-! ### Analyticity at the base point -/

private theorem thetaInner_analytic_coord (D : RealFlagCoordinates F n b) (j : Fin m) :
    AnalyticAt ℝ (fun t : Space n => D.background t j) b :=
  analyticAt_pi_iff.mp (D.background_analytic b D.ordinary_contains) j

private theorem thetaInner_analytic_ofReal {g : Space n → ℝ} (hg : AnalyticAt ℝ g b) :
    AnalyticAt ℝ (fun t => (g t : ℂ)) b :=
  (Complex.ofRealCLM.analyticAt (g b)).comp hg

private theorem thetaInner_analytic_cexp {g : Space n → ℝ} (hg : AnalyticAt ℝ g b) :
    AnalyticAt ℝ (fun t => ((Real.exp (g t) : ℝ) : ℂ)) b :=
  thetaInner_analytic_ofReal (analyticAt_rexp.comp hg)

/-! ### Algebra of constant arrays and monomials -/

private theorem thetaInner_const_mul {g₁ g₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ g₁ b)
    (h₂ : AnalyticAt ℝ g₂ b) :
    flagConstant (b := b) m g₁ * flagConstant (b := b) m g₂ =
      flagConstant (b := b) m (fun t => g₁ t * g₂ t) :=
  (teConst_mul h₁ h₂).symm

private theorem thetaInner_const_mul_mono (κ : ℂ) (ν : Space m) {g : Space n → ℂ}
    (hg : AnalyticAt ℝ g b) :
    flagConstant (b := b) m (fun _ => κ) *
        (flagMonomial (b := b) m ν * flagConstant (b := b) m g) =
      flagMonomial (b := b) m ν * flagConstant (b := b) m (fun t => κ * g t) := by
  have h : flagConstant (b := b) m (fun _ => κ) * flagConstant (b := b) m g =
      flagConstant (b := b) m (fun t => κ * g t) :=
    thetaInner_const_mul analyticAt_const hg
  calc flagConstant (b := b) m (fun _ => κ) * (flagMonomial (b := b) m ν * flagConstant (b := b) m g)
      = flagMonomial (b := b) m ν *
          (flagConstant (b := b) m (fun _ => κ) * flagConstant (b := b) m g) := by ring
    _ = flagMonomial (b := b) m ν * flagConstant (b := b) m (fun t => κ * g t) := by rw [h]

/-! ### Flag evaluation of a scaled coordinate and of an ordinary function times a coordinate -/

private theorem thetaInner_eval_scaled {E : FlagChartExtension D} (P : FlagPresentation E)
    (κ : ℂ) (s : Fin P.count) :
    P.flagEvaluation (fun y => κ * y.1 s) =
      flagConstant (b := b) m (fun _ => κ) *
        (flagMonomial (b := b) m (P.exponent s) *
          flagConstant (b := b) m fun w => P.factor s (complexify w)) := by
  have h : P.flagEvaluation (fun y => κ * y.1 s) =
      P.flagEvaluation (fun _ => κ) * P.flagEvaluation (fun y => y.1 s) :=
    P.flagEvaluation_mul (teSA_const P κ) (teSA_coord P s)
  rw [h, teEval_const, P.flagEvaluation_coordinate]

private theorem thetaInner_eval_ordinary {E : FlagChartExtension D} (P : FlagPresentation E)
    {h : ComplexSpace n → ℂ} {V : Set (ComplexSpace n)} (hV : IsOpen V)
    (hb : complexify b ∈ V) (hh : AnalyticOnNhd ℂ h V) (s : Fin P.count) :
    P.flagEvaluation (fun y => h y.2 * y.1 s) =
      flagConstant (b := b) m (fun t => h (complexify t)) *
        (flagMonomial (b := b) m (P.exponent s) *
          flagConstant (b := b) m fun w => P.factor s (complexify w)) := by
  have hsa : P.SmallAnalytic (fun y => h y.2) := teSA_ordinary P h hV hb hh
  have h1 : P.flagEvaluation (fun y => h y.2 * y.1 s) =
      P.flagEvaluation (fun y => h y.2) * P.flagEvaluation (fun y => y.1 s) :=
    P.flagEvaluation_mul hsa (teSA_coord P s)
  rw [h1, P.flagEvaluation_ordinary hV hb hh, P.flagEvaluation_coordinate]

/-! ### Slot indices of the geometric presentation -/

private theorem thetaInner_slotBlock_val (blk : Fin 6) (u : Fin m) :
    (slotBlock blk u).val = 5 + blk.val * m + u.val := rfl

private theorem thetaInner_block_index (blk : ℕ) (u : Fin m) (hm : 0 < m) :
    (5 + blk * m + u.val - 5) / m = blk ∧ (5 + blk * m + u.val - 5) % m = u.val := by
  have h1 : 5 + blk * m + u.val - 5 = u.val + blk * m := by omega
  rw [h1]
  exact ⟨by rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt u.isLt, zero_add],
    by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]⟩

private theorem thetaInner_exponent_block (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (blk : Fin 6) (u : Fin m) :
    additiveGeomExponent hmodel X G (slotBlock blk u) =
      additiveGeomBlockExp hmodel X G blk.val u := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hnot : ¬ (slotBlock blk u).val < 5 := by
    rw [thetaInner_slotBlock_val]; omega
  have h1 : ((slotBlock blk u).val - 5) / m = blk.val := by
    rw [thetaInner_slotBlock_val]; exact (thetaInner_block_index blk.val u hm).1
  have h2 : (⟨((slotBlock blk u).val - 5) % m, Nat.mod_lt _ hm⟩ : Fin m) = u :=
    Fin.ext (by rw [thetaInner_slotBlock_val]; exact (thetaInner_block_index blk.val u hm).2)
  unfold additiveGeomExponent
  rw [dif_neg hnot]
  show additiveGeomBlockExp hmodel X G (((slotBlock blk u).val - 5) / m)
    ⟨((slotBlock blk u).val - 5) % m, Nat.mod_lt _ hm⟩ = _
  rw [h1, h2]

private theorem thetaInner_factor_block (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (blk : Fin 6) (u : Fin m) :
    additiveGeomFactor hmodel X G (slotBlock blk u) =
      additiveGeomBlockFactor hmodel X G blk.val u := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hnot : ¬ (slotBlock blk u).val < 5 := by
    rw [thetaInner_slotBlock_val]; omega
  have h1 : ((slotBlock blk u).val - 5) / m = blk.val := by
    rw [thetaInner_slotBlock_val]; exact (thetaInner_block_index blk.val u hm).1
  have h2 : (⟨((slotBlock blk u).val - 5) % m, Nat.mod_lt _ hm⟩ : Fin m) = u :=
    Fin.ext (by rw [thetaInner_slotBlock_val]; exact (thetaInner_block_index blk.val u hm).2)
  unfold additiveGeomFactor
  rw [dif_neg hnot]
  show additiveGeomBlockFactor hmodel X G (((slotBlock blk u).val - 5) / m)
    ⟨((slotBlock blk u).val - 5) % m, Nat.mod_lt _ hm⟩ = _
  rw [h1, h2]

private theorem thetaInner_exponent_two (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) (u : Fin m)
    (hu : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0) :
    (additiveGeomPresentation hmodel X G).exponent (slotBlock 2 u) =
      F.coefficient (primaryLead (G.primary r0)) - F.coefficient u := by
  show additiveGeomExponent hmodel X G (slotBlock 2 u) = _
  rw [thetaInner_exponent_block]
  show additiveGeomBlockExp hmodel X G 2 u = _
  simp [additiveGeomBlockExp, hc, hu]

private theorem thetaInner_factor_two (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) (u : Fin m)
    (hu : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0) :
    (additiveGeomPresentation hmodel X G).factor (slotBlock 2 u) =
      fun w => Complex.exp ((additiveChartExtension G).background w u -
        (additiveChartExtension G).background w (primaryLead (G.primary r0))) := by
  show additiveGeomFactor hmodel X G (slotBlock 2 u) = _
  rw [thetaInner_factor_block]
  show additiveGeomBlockFactor hmodel X G 2 u = _
  simp [additiveGeomBlockFactor, hc, hu]

private theorem thetaInner_exponent_zl (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) :
    (additiveGeomPresentation hmodel X G).exponent (slotZlInv m) =
      F.coefficient (primaryLead (G.primary r0)) := by
  show additiveGeomExponent hmodel X G (slotZlInv m) = _
  unfold additiveGeomExponent
  rw [dif_pos (show (slotZlInv m).val < 5 by simp [slotZlInv])]
  show additiveGeomScalarExp hmodel X G 3 = _
  simp [additiveGeomScalarExp, hc]

private theorem thetaInner_factor_zl (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) :
    (additiveGeomPresentation hmodel X G).factor (slotZlInv m) =
      fun w => Complex.exp (-(additiveChartExtension G).background w
          (primaryLead (G.primary r0))) /
        (((G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ) := by
  show additiveGeomFactor hmodel X G (slotZlInv m) = _
  unfold additiveGeomFactor
  rw [dif_pos (show (slotZlInv m).val < 5 by simp [slotZlInv])]
  show additiveGeomScalarFactor hmodel X G 3 = _
  simp [additiveGeomScalarFactor, hc]

/-! ### Germ congruences on the ball of the chart -/

private theorem thetaInner_germ_diff (D : RealFlagCoordinates F n b) (E : FlagChartExtension D)
    (u l : Fin m) :
    (fun s : Space n => Complex.exp (E.background (complexify s) u -
        E.background (complexify s) l)) =ᶠ[𝓝 b]
      (fun t : Space n => ((Real.exp (D.background t u - D.background t l) : ℝ) : ℂ)) := by
  filter_upwards [Metric.ball_mem_nhds b E.radius_positive] with t ht
  simp only [E.real_agreement t ht u, E.real_agreement t ht l, Complex.ofReal_exp,
    Complex.ofReal_sub]

private theorem thetaInner_germ_neg (D : RealFlagCoordinates F n b) (E : FlagChartExtension D)
    (l : Fin m) (c : ℂ) :
    (fun s : Space n => Complex.exp (-E.background (complexify s) l) / c) =ᶠ[𝓝 b]
      (fun t : Space n => ((Real.exp (-D.background t l) : ℝ) : ℂ) / c) := by
  filter_upwards [Metric.ball_mem_nhds b E.radius_positive] with t ht
  simp only [E.real_agreement t ht l, Complex.ofReal_exp, Complex.ofReal_neg]

/-! ### The terms of the primary unit part -/

private theorem thetaInner_term_cond (D : RealFlagCoordinates F n b) (cj cl : ℝ) (i j : Fin m) :
    flagConstant (b := b) m (fun _ => (cj : ℂ)) *
        (flagMonomial (b := b) m (-(F.coefficient j)) *
          flagConstant (b := b) m (fun t => ((Real.exp (D.background t j) : ℝ) : ℂ))) *
      (flagConstant (b := b) m (fun _ => (cl : ℂ)⁻¹) *
          flagMonomial (b := b) m (F.coefficient i) *
        flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ))) =
    flagMonomial (b := b) m (F.coefficient i - F.coefficient j) *
      flagConstant (b := b) m (fun t => ((cj / cl : ℝ) : ℂ) *
        ((Real.exp (D.background t j - D.background t i) : ℝ) : ℂ)) := by
  have ha1 : AnalyticAt ℝ (fun _ : Space n => (cj : ℂ)) b := analyticAt_const
  have ha2 : AnalyticAt ℝ (fun t : Space n => ((Real.exp (D.background t j) : ℝ) : ℂ)) b :=
    thetaInner_analytic_cexp (thetaInner_analytic_coord D j)
  have ha3 : AnalyticAt ℝ (fun _ : Space n => (cl : ℂ)⁻¹) b := analyticAt_const
  have ha4 : AnalyticAt ℝ (fun t : Space n => ((Real.exp (-D.background t i) : ℝ) : ℂ)) b :=
    thetaInner_analytic_cexp (thetaInner_analytic_coord D i).neg
  have ha12 : AnalyticAt ℝ (fun t : Space n => (cj : ℂ) * ((Real.exp (D.background t j) : ℝ) : ℂ)) b :=
    ha1.mul ha2
  have ha123 : AnalyticAt ℝ (fun t : Space n =>
      (cj : ℂ) * ((Real.exp (D.background t j) : ℝ) : ℂ) * (cl : ℂ)⁻¹) b := ha12.mul ha3
  have e12 := thetaInner_const_mul (m := m) ha1 ha2
  have e123 := thetaInner_const_mul (m := m) ha12 ha3
  have e1234 := thetaInner_const_mul (m := m) ha123 ha4
  have hM : flagMonomial (b := b) m (-(F.coefficient j)) *
      flagMonomial (b := b) m (F.coefficient i) =
      flagMonomial (b := b) m (F.coefficient i - F.coefficient j) := by
    rw [teMono_mul, sub_eq_add_neg, add_comm]
  have hfun : (fun t : Space n => (((cj : ℂ) * ((Real.exp (D.background t j) : ℝ) : ℂ)) *
      (cl : ℂ)⁻¹) * ((Real.exp (-D.background t i) : ℝ) : ℂ)) =
      fun t => ((cj / cl : ℝ) : ℂ) * ((Real.exp (D.background t j - D.background t i) : ℝ) : ℂ) := by
    funext t
    simp only [Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.exp_sub, Complex.exp_neg]
    ring
  calc flagConstant (b := b) m (fun _ => (cj : ℂ)) *
        (flagMonomial (b := b) m (-(F.coefficient j)) *
          flagConstant (b := b) m (fun t => ((Real.exp (D.background t j) : ℝ) : ℂ))) *
      (flagConstant (b := b) m (fun _ => (cl : ℂ)⁻¹) *
          flagMonomial (b := b) m (F.coefficient i) *
        flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ)))
      = (flagMonomial (b := b) m (-(F.coefficient j)) * flagMonomial (b := b) m (F.coefficient i)) *
        (flagConstant (b := b) m (fun _ => (cj : ℂ)) *
          flagConstant (b := b) m (fun t => ((Real.exp (D.background t j) : ℝ) : ℂ)) *
          flagConstant (b := b) m (fun _ => (cl : ℂ)⁻¹) *
          flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ))) := by
        ring
    _ = flagMonomial (b := b) m (F.coefficient i - F.coefficient j) *
          flagConstant (b := b) m (fun t => ((cj / cl : ℝ) : ℂ) *
            ((Real.exp (D.background t j - D.background t i) : ℝ) : ℂ)) := by
        rw [hM, e12, e123, e1234, hfun]

private theorem thetaInner_term_lead (D : RealFlagCoordinates F n b) {cl : ℝ} (hcl : cl ≠ 0)
    (i : Fin m) :
    flagConstant (b := b) m (fun _ => (cl : ℂ)) *
        (flagMonomial (b := b) m (-(F.coefficient i)) *
          flagConstant (b := b) m (fun t => ((Real.exp (D.background t i) : ℝ) : ℂ))) *
      (flagConstant (b := b) m (fun _ => (cl : ℂ)⁻¹) *
          flagMonomial (b := b) m (F.coefficient i) *
        flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ))) = 1 := by
  rw [thetaInner_term_cond D cl cl i i, sub_self, teMono_zero, one_mul]
  have hf : (fun t : Space n => ((cl / cl : ℝ) : ℂ) *
      ((Real.exp (D.background t i - D.background t i) : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by
    funext t
    simp [div_self hcl]
  rw [hf, teConst_one]

private theorem thetaInner_rhs_term (D : RealFlagCoordinates F n b) (c : Space m) (l : Fin m)
    (hcl : c l ≠ 0) (hbelow : ∀ j, j < l → c j = 0) (j : Fin m) :
    flagConstant (b := b) m (fun _ => (c j : ℂ)) *
        (flagMonomial (b := b) m (-(F.coefficient j)) *
          flagConstant (b := b) m (fun t => ((Real.exp (D.background t j) : ℝ) : ℂ))) *
      (flagConstant (b := b) m (fun _ => (c l : ℂ)⁻¹) *
          flagMonomial (b := b) m (F.coefficient l) *
        flagConstant (b := b) m (fun t => ((Real.exp (-D.background t l) : ℝ) : ℂ))) =
    (if l < j ∧ c j ≠ 0 then
        flagMonomial (b := b) m (F.coefficient l - F.coefficient j) *
          flagConstant (b := b) m (fun t => ((c j / c l : ℝ) : ℂ) *
            ((Real.exp (D.background t j - D.background t l) : ℝ) : ℂ))
      else 0) +
    (if j = l then 1 else 0) := by
  by_cases hjl : j = l
  · rw [hjl, if_neg (fun h : l < l ∧ c l ≠ 0 => lt_irrefl l h.1), if_pos rfl, zero_add]
    exact thetaInner_term_lead D hcl l
  · by_cases hcj : c j = 0
    · rw [if_neg (fun h : l < j ∧ c j ≠ 0 => h.2 hcj), if_neg hjl, add_zero, hcj]
      simp only [Complex.ofReal_zero, teConst_zero, zero_mul]
    · have hlt : l < j := by
        rcases lt_trichotomy j l with h | h | h
        · exact absurd (hbelow j h) hcj
        · exact absurd h hjl
        · exact h
      rw [if_pos (show l < j ∧ c j ≠ 0 from ⟨hlt, hcj⟩), if_neg hjl, add_zero]
      exact thetaInner_term_cond D (c j) (c l) l j

/-- For a primary inner clock, the flag evaluation of its unit part `θ_q` in the geometric presentation
is the formal unit part `Θ` of the inner primary combination.

Proof sketch. As `flagEvaluation_additiveThetaQ` (`TerminalIdentity/ThetaOuter.lean`), with
`P0 := G.primary r0`, `l := primaryLead P0`, `A1 := P0.coefficient l`, `o := P0.ordinary.value`:
`additiveThetaInner G y = ∑_{u, l < u ∧ P0.coefficient u ≠ 0} (P0.coefficient u / A1) y_{slotBlock 2 u} +
chartClock0Ord G y.2 * y_{slotZlInv m}` (`PrefixShiftsBase.lean:1502`, rewrite the `match` with `hc`); the
slot data are `P.exponent (slotBlock 2 u) = F_l - F_u`, `P.factor (slotBlock 2 u) w = exp (E.background w u
- E.background w l)` under the condition and `P.exponent (slotZlInv m) = F_l`, `P.factor (slotZlInv m) w =
exp (-E.background w l) / A1` (unfold `additiveGeomExponent`/`additiveGeomFactor` with `hc`;
`(5 + 2 * m + u - 5) / m = 2`), and `chartClock0Ord_real_agreement` (`PrefixShiftsBase.lean:795`) with
`hc` gives `o`. Expand `primaryUnitPart D P0` as there. Source: `06-additive.tex:1185–1196`. -/
theorem flagEvaluation_additiveThetaInner (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) :
    (additiveGeomPresentation hmodel X G).flagEvaluation (additiveThetaInner G) =
      primaryUnitPart D (G.primary r0) := by
  have hcl : (G.primary r0).coefficient (primaryLead (G.primary r0)) ≠ 0 :=
    ((Classical.choose_spec (G.primary r0).positive_leading).1).ne'
  have hbelow : ∀ j, j < primaryLead (G.primary r0) → (G.primary r0).coefficient j = 0 :=
    (Classical.choose_spec (G.primary r0).positive_leading).2
  have hord : clockOrdinaryPart_local (G.clockExpression 0) = (G.primary r0).ordinary.value := by
    rw [hc]; rfl
  have hθ : additiveThetaInner G = fun y =>
      (∑ u : Fin m, if primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 then
          (((G.primary r0).coefficient u /
            (G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ) *
              y.1 (slotBlock 2 u)
        else 0) + chartClock0Ord G y.2 * y.1 (slotZlInv m) := by
    funext y
    simp only [additiveThetaInner, hc]
  have hV : IsOpen (additiveChartData G).clock0.domain := (additiveChartData G).clock0.domain_open
  have hb0 : complexify b ∈ (additiveChartData G).clock0.domain :=
    (additiveChartData G).clock0.ball_domain b
      (Metric.mem_ball_self (additiveChartExtension G).radius_positive)
  have hanal : AnalyticOnNhd ℂ (chartClock0Ord G) (additiveChartData G).clock0.domain :=
    (additiveChartData G).clock0.analytic
  have hsa_u : ∀ u ∈ (Finset.univ : Finset (Fin m)),
      (additiveGeomPresentation hmodel X G).SmallAnalytic
        (fun y => if primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 then
            (((G.primary r0).coefficient u /
              (G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ) *
                y.1 (slotBlock 2 u)
          else 0) := by
    intro u _
    by_cases hu : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0
    · simp only [if_pos hu]
      exact teSA_mul _ (teSA_const _ _) (teSA_coord _ _)
    · simp only [if_neg hu]
      exact teSA_const _ _
  have hsa_zl : (additiveGeomPresentation hmodel X G).SmallAnalytic
      (fun y => chartClock0Ord G y.2 * y.1 (slotZlInv m)) :=
    teSA_mul _ (teSA_ordinary _ _ hV hb0 hanal) (teSA_coord _ _)
  have hev : ∀ u : Fin m, (additiveGeomPresentation hmodel X G).flagEvaluation
      (fun y => if primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 then
          (((G.primary r0).coefficient u /
            (G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ) *
              y.1 (slotBlock 2 u)
        else 0) =
      if primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 then
          flagMonomial (b := b) m (F.coefficient (primaryLead (G.primary r0)) - F.coefficient u) *
            flagConstant (b := b) m (fun t =>
              (((G.primary r0).coefficient u /
                (G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ) *
                  ((Real.exp (D.background t u - D.background t (primaryLead (G.primary r0))) :
                    ℝ) : ℂ))
        else 0 := by
    intro u
    by_cases hu : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0
    · simp only [if_pos hu]
      rw [thetaInner_eval_scaled, thetaInner_exponent_two hmodel X G hc u hu,
        thetaInner_factor_two hmodel X G hc u hu]
      dsimp only
      rw [teConst_congr (thetaInner_germ_diff D (additiveChartExtension G) u
        (primaryLead (G.primary r0)))]
      exact thetaInner_const_mul_mono _ _
        (thetaInner_analytic_cexp ((thetaInner_analytic_coord D u).sub
          (thetaInner_analytic_coord D (primaryLead (G.primary r0)))))
    · simp only [if_neg hu]
      exact teEval_zero _
  have hB : (additiveGeomPresentation hmodel X G).flagEvaluation
      (fun y => chartClock0Ord G y.2 * y.1 (slotZlInv m)) =
      flagConstant (b := b) m (fun t => (((G.primary r0).ordinary.value t : ℝ) : ℂ)) *
        (flagMonomial (b := b) m (F.coefficient (primaryLead (G.primary r0))) *
          flagConstant (b := b) m (fun t =>
            ((Real.exp (-D.background t (primaryLead (G.primary r0))) : ℝ) : ℂ) /
              (((G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ))) := by
    have hO : (fun t : Space n => chartClock0Ord G (complexify t)) =ᶠ[𝓝 b]
        (fun t : Space n => (((G.primary r0).ordinary.value t : ℝ) : ℂ)) := by
      filter_upwards [Metric.ball_mem_nhds b (additiveChartExtension G).radius_positive]
        with t ht
      simp only [chartClock0Ord_real_agreement G t ht, hord]
    rw [thetaInner_eval_ordinary (additiveGeomPresentation hmodel X G) hV hb0 hanal (slotZlInv m),
      thetaInner_exponent_zl hmodel X G hc, thetaInner_factor_zl hmodel X G hc]
    dsimp only
    rw [teConst_congr hO, teConst_congr (thetaInner_germ_neg D (additiveChartExtension G)
      (primaryLead (G.primary r0))
      (((G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ))]
  have hfac : flagConstant (b := b) m (fun t =>
      ((Real.exp (-D.background t (primaryLead (G.primary r0))) : ℝ) : ℂ) /
        (((G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ)) =
      flagConstant (b := b) m (fun _ =>
          (((G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ)⁻¹) *
        flagConstant (b := b) m (fun t =>
          ((Real.exp (-D.background t (primaryLead (G.primary r0))) : ℝ) : ℂ)) := by
    have hneg : AnalyticAt ℝ (fun t : Space n =>
        ((Real.exp (-D.background t (primaryLead (G.primary r0))) : ℝ) : ℂ)) b :=
      thetaInner_analytic_cexp (g := fun t : Space n => -D.background t (primaryLead (G.primary r0)))
        (thetaInner_analytic_coord D (primaryLead (G.primary r0))).neg
    rw [thetaInner_const_mul (m := m) analyticAt_const hneg]
    congr 1
    funext t
    ring
  rw [hθ, (additiveGeomPresentation hmodel X G).flagEvaluation_add (teSA_sum _ _ hsa_u) hsa_zl,
    teEval_sum _ _ hsa_u, Finset.sum_congr rfl (fun u _ => hev u), hB, hfac]
  unfold primaryUnitPart primaryFormal primaryLeadInverse formalScale
  rw [add_mul, Finset.sum_mul, Finset.sum_congr rfl (fun j _ =>
    thetaInner_rhs_term D (G.primary r0).coefficient (primaryLead (G.primary r0)) hcl hbelow j),
    Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end Hilbert16.AdditiveA
