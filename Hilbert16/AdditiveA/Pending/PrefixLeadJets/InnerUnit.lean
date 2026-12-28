import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomArguments
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ScaleNodeLog
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ThetaInnerPoint
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # The primary inner clock as its leading term times a unit -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private lemma innerUnit_lead_spec (P : PrimaryCombination D) :
    0 < P.coefficient (primaryLead P) ∧ ∀ j, j < primaryLead P → P.coefficient j = 0 :=
  Classical.choose_spec P.positive_leading

/-- The lower bound `8/3 < π`, from `cos (4/3) > 0` and the monotonicity of cosine on `[0, π]`. -/
private lemma innerUnit_pi_gt : (8 / 3 : ℝ) < Real.pi := by
  have h23 : (7 / 9 : ℝ) ≤ Real.cos (2 / 3) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := 2 / 3)
    norm_num at h
    linarith
  have h43 : Real.cos (4 / 3) = 2 * Real.cos (2 / 3) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    norm_num
  have hpos : 0 < Real.cos (4 / 3) := by
    rw [h43]
    nlinarith [h23]
  by_contra hcon
  have hcon' : Real.pi ≤ 8 / 3 := not_lt.mp hcon
  have hle := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi / 2) (y := 4 / 3)
    (by linarith [Real.pi_pos]) (by linarith [Real.two_le_pi]) (by linarith)
  rw [Real.cos_pi_div_two] at hle
  linarith

/-- A real angle of modulus at most `π/2` whose sine has modulus at most `s` has modulus at most
`2 s`, by Jordan's inequality `2/π · x ≤ sin x` on `[0, π/2]`. -/
private lemma innerUnit_abs_le_of_sin_abs_le (a s : ℝ) (hs : 0 ≤ s) (ha : |a| ≤ Real.pi / 2)
    (hsin : |Real.sin a| ≤ s) : |a| ≤ 2 * s := by
  have hpi_pos := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi_nonneg : 0 ≤ Real.pi / 2 := by linarith
  have hsle : Real.sin a ≤ s := (le_abs_self _).trans hsin
  have hsle' : -Real.sin a ≤ s := (neg_le_abs _).trans hsin
  have hπs : Real.pi / 2 * s ≤ 2 * s := mul_le_mul_of_nonneg_right (by linarith) hs
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h] at ha ⊢
    have hmul := Real.mul_le_sin (x := a) h ha
    have e : Real.pi / 2 * (2 / Real.pi * a) = a := by field_simp
    calc a = Real.pi / 2 * (2 / Real.pi * a) := e.symm
      _ ≤ Real.pi / 2 * Real.sin a := mul_le_mul_of_nonneg_left hmul hpi_nonneg
      _ ≤ Real.pi / 2 * s := mul_le_mul_of_nonneg_left hsle hpi_nonneg
      _ ≤ 2 * s := hπs
  · rw [abs_of_nonpos h] at ha ⊢
    have hmul := Real.mul_le_sin (x := -a) (by linarith) (by linarith)
    rw [Real.sin_neg] at hmul
    have e : Real.pi / 2 * (2 / Real.pi * -a) = -a := by field_simp
    calc -a = Real.pi / 2 * (2 / Real.pi * -a) := e.symm
      _ ≤ Real.pi / 2 * -Real.sin a := mul_le_mul_of_nonneg_left hmul hpi_nonneg
      _ ≤ Real.pi / 2 * s := mul_le_mul_of_nonneg_left hsle' hpi_nonneg
      _ ≤ 2 * s := hπs

/-- For `‖Θ‖ ≤ 1/32`, the principal logarithm of `1 + Θ` has imaginary part at most `2/31`. -/
private lemma innerUnit_log_im_bound {Θ : ℂ} (hΘ : ‖Θ‖ ≤ 1 / 32) :
    |(Complex.log (1 + Θ)).im| ≤ 2 / 31 := by
  have hreT := (abs_le.mp (Complex.abs_re_le_norm Θ)).1
  have hre : 0 ≤ (1 + Θ).re := by
    have e : (1 + Θ).re = 1 + Θ.re := by simp
    rw [e]
    linarith
  have hnorm : 31 / 32 ≤ ‖1 + Θ‖ := by
    have h := norm_sub_le (1 + Θ) Θ
    have e : (1 + Θ) - Θ = 1 := by ring
    rw [e, norm_one] at h
    linarith
  have him : |(1 + Θ).im| ≤ 1 / 32 := by
    have e : (1 + Θ).im = Θ.im := by simp
    rw [e]
    exact (Complex.abs_im_le_norm Θ).trans hΘ
  have hpos : 0 < ‖1 + Θ‖ := by linarith
  have hsin : |Real.sin (1 + Θ).arg| ≤ 1 / 31 := by
    rw [Complex.sin_arg, abs_div, abs_of_nonneg (norm_nonneg _), div_le_iff₀ hpos]
    linarith
  have harg : |(1 + Θ).arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hre
  have key := innerUnit_abs_le_of_sin_abs_le (1 + Θ).arg (1 / 31) (by norm_num) harg hsin
  rw [Complex.log_im]
  linarith

private lemma innerUnit_exp_neg_log {c : ℝ} (hc : 0 < c) :
    Complex.exp (-(Real.log c : ℂ)) = (c : ℂ)⁻¹ := by
  rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hc]

private lemma innerUnit_exp_innerLeadLog (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (x : ComplexSpace (n + k))
    (hA : 0 < (G.primary r0).coefficient (primaryLead (G.primary r0))) :
    Complex.exp (innerLeadLog G r0 x) =
      (((G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ) *
        flagScales (additiveChartExtension G) x (primaryLead (G.primary r0)) := by
  rw [flagScales_eq_exp_nodeScaleLog (additiveChartExtension G) x
    ((G.primary r0).primary_logs _ hA.ne')]
  simp only [innerLeadLog]
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hA]

/-- One term of the inner sum: the clock term `c_u Z_u` times `exp (-innerLeadLog)` equals the
term of the correction sum plus the indicator of the leading node. -/
private lemma innerUnit_term {m : ℕ} (c : Fin m → ℝ) (l u : Fin m) (hA : 0 < c l)
    (hlow : ∀ j, j < l → c j = 0) (z N : Fin m → ℂ) (q : ℂ)
    (hz : ∀ v, c v ≠ 0 → z v = Complex.exp (N v))
    (hq : q = ((c l : ℝ) : ℂ)⁻¹ * Complex.exp (-N l)) :
    ((c u : ℝ) : ℂ) * z u * q =
      (if l < u ∧ c u ≠ 0 then ((c u / c l : ℝ) : ℂ) * Complex.exp (N u - N l) else 0) +
        (if u = l then 1 else 0) := by
  have hAc : ((c l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  by_cases hcu : c u = 0
  · have hul : u ≠ l := fun h => by
      rw [h] at hcu
      exact hA.ne' hcu
    simp [hcu, hul]
  · rcases lt_trichotomy l u with h | h | h
    · rw [if_pos (show l < u ∧ c u ≠ 0 from ⟨h, hcu⟩), if_neg h.ne', hz u hcu, hq,
        Complex.exp_sub, Complex.exp_neg]
      push_cast
      ring
    · subst h
      rw [if_neg (show ¬(l < l ∧ c l ≠ 0) from fun h' => lt_irrefl _ h'.1),
        if_pos (rfl : l = l), hz _ hcu, hq]
      have h1 : ((c l : ℝ) : ℂ) * ((c l : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hAc
      have h2 : Complex.exp (N l) * Complex.exp (-N l) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      linear_combination (Complex.exp (N l) * Complex.exp (-N l)) * h1 + h2
    · exact absurd (hlow u h) hcu

/-- The sum over all nodes of the terms in `innerUnit_term`. -/
private lemma innerUnit_sum {m : ℕ} (c : Fin m → ℝ) (l : Fin m) (hA : 0 < c l)
    (hlow : ∀ j, j < l → c j = 0) (z N : Fin m → ℂ) (q : ℂ)
    (hz : ∀ v, c v ≠ 0 → z v = Complex.exp (N v))
    (hq : q = ((c l : ℝ) : ℂ)⁻¹ * Complex.exp (-N l)) :
    ∑ u, ((c u : ℝ) : ℂ) * z u * q =
      (∑ u, (if l < u ∧ c u ≠ 0 then ((c u / c l : ℝ) : ℂ) * Complex.exp (N u - N l) else 0)) +
        1 := by
  rw [Finset.sum_congr rfl (fun u _ => innerUnit_term c l u hA hlow z N q hz hq),
    Finset.sum_add_distrib]
  simp

/-- The inner correction at the geometric point is a sum over the nodes above the leading node
plus the ordinary part of the inner clock times `exp (-innerLeadLog)`. -/
private lemma innerUnit_theta_eq (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) :
    additiveThetaInner G (additiveGeomPoint hmodel X G x) =
      (∑ u : Fin m, (if primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 then
          ((((G.primary r0).coefficient u / (G.primary r0).coefficient
            (primaryLead (G.primary r0)) : ℝ)) : ℂ) *
            Complex.exp (nodeScaleLog (additiveChartExtension G) u x -
              nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x)
          else 0)) +
        chartClock0Ord G (complexOrdinaryPart x) * Complex.exp (-innerLeadLog G r0 x) := by
  obtain ⟨-, hZl, -, hB2, -⟩ := (additiveGeom_argument_formulas hmodel X G x).2.2.2.2 r0 hc
  simp only [additiveThetaInner, hc, additiveGeomPoint]
  rw [hZl]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0
  · rw [if_pos h, if_pos h, hB2 u h.1 h.2]
  · rw [if_neg h, if_neg h]

/-- At the geometric point, `1 + Θ_q` is the inner clock divided by `exp (innerLeadLog)`. -/
private lemma innerUnit_one_add_theta (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) :
    1 + additiveThetaInner G (additiveGeomPoint hmodel X G x) =
      chartClock0Val G x * Complex.exp (-innerLeadLog G r0 x) := by
  have hlead := innerUnit_lead_spec (G.primary r0)
  have hA : 0 < (G.primary r0).coefficient (primaryLead (G.primary r0)) := hlead.1
  have hq : Complex.exp (-innerLeadLog G r0 x) =
      ((((G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ))⁻¹ *
        Complex.exp (-nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x) := by
    simp only [innerLeadLog]
    rw [neg_add, Complex.exp_add, innerUnit_exp_neg_log hA]
  have hcoef : ∀ u : Fin m,
      ((clockCoefficients_local (G.clockExpression 0) u : ℝ) : ℂ) =
        (((G.primary r0).coefficient u : ℝ) : ℂ) := by
    intro u
    rw [hc]
    rfl
  have hsum : ∑ u : Fin m, (((G.primary r0).coefficient u : ℝ) : ℂ) *
        flagScales (additiveChartExtension G) x u * Complex.exp (-innerLeadLog G r0 x) =
      (∑ u : Fin m, (if primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 then
          ((((G.primary r0).coefficient u / (G.primary r0).coefficient
            (primaryLead (G.primary r0)) : ℝ)) : ℂ) *
            Complex.exp (nodeScaleLog (additiveChartExtension G) u x -
              nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x)
          else 0)) + 1 :=
    innerUnit_sum (G.primary r0).coefficient (primaryLead (G.primary r0)) hA hlead.2
      (flagScales (additiveChartExtension G) x)
      (fun v => nodeScaleLog (additiveChartExtension G) v x)
      (Complex.exp (-innerLeadLog G r0 x))
      (fun v hv => flagScales_eq_exp_nodeScaleLog (additiveChartExtension G) x
        ((G.primary r0).primary_logs v hv))
      hq
  rw [innerUnit_theta_eq hmodel X G x hc, chartClock0Val_eq_sum]
  simp only [hcoef]
  rw [add_mul, Finset.sum_mul]
  linear_combination (-1 : ℂ) * hsum

/-- On the ordinary ball of radius `3/2 · additiveOrdRadius`, the ordinary part of the inner clock
is below its bound on the target set. -/
private lemma innerUnit_ordinary_bound (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (y : ComplexSpace (n + k))
    (hy : complexOrdinaryPart y ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G)) :
    ‖chartClock0Ord G (complexOrdinaryPart y)‖ <
      |(clockOrdinaryPart_local (G.clockExpression 0)) b| + 1 := by
  have hr := additiveOrdRadius_pos X G
  have hball : Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
      Metric.ball (complexify b) (4 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith)
  have hT : complexOrdinaryPart y ∈ additiveOrdTarget X G :=
    ball_four_additiveOrdRadius_subset X G (hball hy)
  rcases hT with ⟨-, -, h0, -, -⟩
  exact h0

/-- The algebra of the inner correction: with `‖Θ‖ ≤ 1/32`, the clock `V` equals
`(1 + Θ) A₁ Z_l` and has the stated modulus bound. -/
private lemma innerUnit_core_algebra (A1 K0 : ℝ) {zl C0 S q V Θ : ℂ}
    (hA1 : 0 < A1) (hK0 : 0 < K0) (hM : 64 * K0 / A1 + 1 ≤ ‖zl‖)
    (hC0 : ‖C0‖ < K0) (hS : ‖S‖ ≤ 1 / 64)
    (hΘ : Θ = S + C0 * q) (hq : q * ((A1 : ℂ) * zl) = 1)
    (hId : 1 + Θ = V * q) :
    ‖Θ‖ ≤ 1 / 32 ∧ 1 + Θ ≠ 0 ∧ V = (1 + Θ) * ((A1 : ℂ) * zl) ∧ V ≠ 0 ∧
      ‖V‖ ≤ 2 * A1 * ‖zl‖ := by
  have hdiv : 0 ≤ 64 * K0 / A1 := div_nonneg (by linarith) hA1.le
  have hzl1 : 1 ≤ ‖zl‖ := by linarith
  have hzpos : 0 < ‖zl‖ := by linarith
  have hWn : ‖(A1 : ℂ) * zl‖ = A1 * ‖zl‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA1.le]
  have hqn : ‖q‖ * (A1 * ‖zl‖) = 1 := by
    rw [← hWn, ← norm_mul, hq, norm_one]
  have hqn' : A1 * ‖zl‖ * ‖q‖ = 1 := by
    rw [mul_comm]
    exact hqn
  have hAe : A1 * (64 * K0 / A1) = 64 * K0 := by
    field_simp
  have hA16 : 64 * K0 ≤ A1 * ‖zl‖ := by
    have := mul_le_mul_of_nonneg_left hM hA1.le
    rw [mul_add, hAe, mul_one] at this
    linarith
  have hqK : ‖C0‖ * ‖q‖ ≤ 1 / 64 := by
    have h1 : ‖C0‖ * ‖q‖ ≤ K0 * ‖q‖ := mul_le_mul_of_nonneg_right hC0.le (norm_nonneg _)
    have h2 : 64 * K0 * ‖q‖ ≤ A1 * ‖zl‖ * ‖q‖ :=
      mul_le_mul_of_nonneg_right hA16 (norm_nonneg _)
    linarith
  have hΘn : ‖Θ‖ ≤ 1 / 32 := by
    rw [hΘ]
    calc ‖S + C0 * q‖ ≤ ‖S‖ + ‖C0 * q‖ := norm_add_le _ _
      _ ≤ 1 / 64 + 1 / 64 := by
        rw [norm_mul]
        linarith
      _ = 1 / 32 := by norm_num
  have h1Θ : 1 + Θ ≠ 0 := by
    intro h
    have hΘeq : Θ = -1 := by linear_combination h
    rw [hΘeq, norm_neg, norm_one] at hΘn
    norm_num at hΘn
  have hVW : V = (1 + Θ) * ((A1 : ℂ) * zl) := by
    rw [hId, mul_assoc, hq, mul_one]
  have hW0 : (A1 : ℂ) * zl ≠ 0 := by
    intro h
    have h' : A1 * ‖zl‖ = 0 := by
      rw [← hWn, h, norm_zero]
    exact (mul_pos hA1 hzpos).ne' h'
  have hV0 : V ≠ 0 := by
    rw [hVW]
    exact mul_ne_zero h1Θ hW0
  have hV_norm : ‖V‖ ≤ 2 * A1 * ‖zl‖ := by
    have h2 : ‖1 + Θ‖ ≤ 2 := by
      calc ‖1 + Θ‖ ≤ ‖(1 : ℂ)‖ + ‖Θ‖ := norm_add_le _ _
        _ ≤ 2 := by
          rw [norm_one]
          linarith
    rw [hVW, norm_mul, hWn]
    calc ‖1 + Θ‖ * (A1 * ‖zl‖) ≤ 2 * (A1 * ‖zl‖) :=
          mul_le_mul_of_nonneg_right h2 (mul_pos hA1 hzpos).le
      _ = 2 * A1 * ‖zl‖ := by ring
  exact ⟨hΘn, h1Θ, hVW, hV0, hV_norm⟩

/-- The principal logarithm of the inner clock: its imaginary part stays in `(-π, π]`, so
`Complex.log_exp` applies. -/
private lemma innerUnit_log_core (IL Θ V : ℂ) (hIL : |IL.im| ≤ 5 / 2) (hΘ : ‖Θ‖ ≤ 1 / 32)
    (h1Θ : 1 + Θ ≠ 0) (hV : V = (1 + Θ) * Complex.exp IL) :
    Complex.log V = IL + Complex.log (1 + Θ) := by
  have hL := innerUnit_log_im_bound hΘ
  obtain ⟨h1, h2⟩ := abs_le.mp hIL
  obtain ⟨h3, h4⟩ := abs_le.mp hL
  have hpi := innerUnit_pi_gt
  have hlo : -Real.pi < (IL + Complex.log (1 + Θ)).im := by
    rw [Complex.add_im]
    linarith
  have hhi : (IL + Complex.log (1 + Θ)).im ≤ Real.pi := by
    rw [Complex.add_im]
    linarith
  have hexp : (1 + Θ) * Complex.exp IL = Complex.exp (IL + Complex.log (1 + Θ)) := by
    rw [Complex.exp_add, Complex.exp_log h1Θ]
    ring
  rw [hV, hexp, Complex.log_exp hlo hhi]

/-- For a primary inner clock with leading node `l` and coefficient `A₁ := c_l`, at an input whose
scales from `l` on decrease by a large factor and whose scale at `l` is large: the inner correction
`Θ_q` is below `1/8`, the inner clock has the principal logarithm `innerLeadLog + log (1 + Θ_q)` when
the lifted phase at `l` is at most `5/2`, and `‖q‖ ≤ 2 A₁ ‖Z_l‖`.

Proof sketch: as `additive_outerUnit_of_scales` (`OuterUnit.lean`) for the inner primary:
`one_add_additiveThetaInner_geomPoint` (`ThetaInnerPoint.lean`), `flagScales_eq_exp_nodeScaleLog` at `l`
(dependent: `primaryLead_not_free_local`), `chartClock0Val_eq_sum` with `hc`, the ordinary part bounded by
`|clockOrdinaryPart_local (G.clockExpression 0) b| + 1` on `additiveOrdTarget`, `Complex.log_exp`.
Source: `06-additive.tex:1211–1252`. -/
theorem additive_innerUnit_of_scales (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) :
    ∃ D₀ M₀ : ℝ, 1 ≤ D₀ ∧ 1 ≤ M₀ ∧ ∀ y : ComplexSpace (n + k),
      complexOrdinaryPart y ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      (∀ c' : Fin m, primaryLead (G.primary r0) < c' →
        D₀ * ‖flagScales (additiveChartExtension G) y c'‖ ≤
          ‖flagScales (additiveChartExtension G) y (primaryLead (G.primary r0))‖) →
      M₀ ≤ ‖flagScales (additiveChartExtension G) y (primaryLead (G.primary r0))‖ →
      |(nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) y).im| ≤ 5 / 2 →
      ‖additiveThetaInner G (additiveGeomPoint hmodel X G y)‖ < 1 / 8 ∧
      chartClock0Val G y ≠ 0 ∧
      Complex.log (chartClock0Val G y) = innerLeadLog G r0 y +
        Complex.log (1 + additiveThetaInner G (additiveGeomPoint hmodel X G y)) ∧
      ‖chartClock0Val G y‖ ≤ 2 * (G.primary r0).coefficient (primaryLead (G.primary r0)) *
        ‖flagScales (additiveChartExtension G) y (primaryLead (G.primary r0))‖ := by
  obtain ⟨A1, hA1⟩ : ∃ A1 : ℝ, A1 = (G.primary r0).coefficient (primaryLead (G.primary r0)) :=
    ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = |(clockOrdinaryPart_local (G.clockExpression 0)) b| + 1 :=
    ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ u : Fin m, |(G.primary r0).coefficient u| / A1 :=
    ⟨_, rfl⟩
  have hA' : 0 < (G.primary r0).coefficient (primaryLead (G.primary r0)) :=
    (innerUnit_lead_spec (G.primary r0)).1
  have hA : 0 < A1 := by
    rw [hA1]
    exact hA'
  have hlow := (innerUnit_lead_spec (G.primary r0)).2
  have hK0pos : 0 < K0 := by
    rw [hK0]
    positivity
  have hTnn : 0 ≤ T := by
    rw [hT]
    exact Finset.sum_nonneg fun u _ => div_nonneg (abs_nonneg _) hA.le
  have hdiv0 : 0 ≤ 64 * K0 / A1 := div_nonneg (by linarith) hA.le
  refine ⟨64 * T + 1, 64 * K0 / A1 + 1, by linarith, by linarith, ?_⟩
  intro y hy hD hM hIm
  rw [← hA1]
  have hzlpos : 0 < ‖flagScales (additiveChartExtension G) y (primaryLead (G.primary r0))‖ := by
    linarith
  -- the sum over the nodes above the leading node is at most `1/32`
  have hS : ‖∑ u : Fin m, (if primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 then
          ((((G.primary r0).coefficient u / (G.primary r0).coefficient
            (primaryLead (G.primary r0)) : ℝ)) : ℂ) *
            Complex.exp (nodeScaleLog (additiveChartExtension G) u y -
              nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) y)
          else 0)‖ ≤ 1 / 64 := by
    rw [← hA1]
    have hz_l : flagScales (additiveChartExtension G) y (primaryLead (G.primary r0)) =
        Complex.exp (nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) y) :=
      flagScales_eq_exp_nodeScaleLog (additiveChartExtension G) y
        ((G.primary r0).primary_logs _ hA'.ne')
    have hT32 : T * (1 / (64 * T + 1)) ≤ 1 / 64 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hterm : ∀ u : Fin m,
        ‖(if primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 then
          ((((G.primary r0).coefficient u / A1 : ℝ)) : ℂ) *
            Complex.exp (nodeScaleLog (additiveChartExtension G) u y -
              nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) y)
          else 0)‖ ≤ |(G.primary r0).coefficient u| / A1 * (1 / (64 * T + 1)) := by
      intro u
      by_cases h : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0
      · have hzu := flagScales_eq_exp_nodeScaleLog (additiveChartExtension G) y
          ((G.primary r0).primary_logs u h.2)
        have hratio : ‖flagScales (additiveChartExtension G) y u‖ /
            ‖flagScales (additiveChartExtension G) y (primaryLead (G.primary r0))‖ ≤
            1 / (64 * T + 1) := by
          rw [div_le_div_iff₀ hzlpos (by linarith)]
          linarith [hD u h.1]
        rw [if_pos h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hA,
          Complex.exp_sub, ← hzu, ← hz_l, norm_div]
        exact mul_le_mul_of_nonneg_left hratio (div_nonneg (abs_nonneg _) hA.le)
      · rw [if_neg h, norm_zero]
        exact mul_nonneg (div_nonneg (abs_nonneg _) hA.le)
          (div_nonneg zero_le_one (by linarith))
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun u _ => hterm u) ?_
    rw [← Finset.sum_mul, ← hT]
    exact hT32
  have hId := innerUnit_one_add_theta hmodel X G y hc
  have hTh := innerUnit_theta_eq hmodel X G y hc
  have hW := innerUnit_exp_innerLeadLog G r0 y hA'
  rw [← hA1] at hW
  have hC0 := innerUnit_ordinary_bound X G y hy
  rw [← hK0] at hC0
  have hqW : Complex.exp (-innerLeadLog G r0 y) * Complex.exp (innerLeadLog G r0 y) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hq : Complex.exp (-innerLeadLog G r0 y) *
      ((A1 : ℂ) * flagScales (additiveChartExtension G) y (primaryLead (G.primary r0))) = 1 := by
    rw [← hW]
    exact hqW
  have hM' : 64 * K0 / A1 + 1 ≤
      ‖flagScales (additiveChartExtension G) y (primaryLead (G.primary r0))‖ := hM
  obtain ⟨hΘn, h1Θ, hVW, hV0, hVn⟩ :=
    innerUnit_core_algebra A1 K0 hA hK0pos hM' hC0 hS hTh hq hId
  have hIL : |(innerLeadLog G r0 y).im| ≤ 5 / 2 := by
    have him : (innerLeadLog G r0 y).im =
        (nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) y).im := by
      simp [innerLeadLog]
    rw [him]
    exact hIm
  have hV' : chartClock0Val G y = (1 + additiveThetaInner G (additiveGeomPoint hmodel X G y)) *
      Complex.exp (innerLeadLog G r0 y) := by
    rw [hW]
    exact hVW
  refine ⟨lt_of_le_of_lt hΘn (by norm_num), hV0, ?_, hVn⟩
  exact innerUnit_log_core (innerLeadLog G r0 y) _ _ hIL hΘn h1Θ hV'

end Hilbert16.AdditiveA
