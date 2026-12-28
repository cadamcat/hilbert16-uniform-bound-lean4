import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.InnerArgSmall
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.InnerLiftedPrincipal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LiftedArgs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LiftedArgsPoint
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.OuterLeadLower
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.RatioLeadLower
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ThetaInnerPoint
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-! # The small arguments on the fringe of the band `r = σ(F_i − F_l)` -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A quadratic weight against a decaying exponential: `(2 + t)^2 e^{-ρ t} ≤ 6 + 6/ρ^2` for `t ≥ 0`. -/
private theorem rBandArgs_sq_mul_exp_le (ρ t : ℝ) (hρ : 0 < ρ) (ht : 0 ≤ t) :
    (2 + t) ^ 2 * Real.exp (-(ρ * t)) ≤ 6 + 6 / ρ ^ 2 := by
  have hx : 0 ≤ ρ * t := mul_nonneg hρ.le ht
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have hE1 : 1 ≤ Real.exp (ρ * t) := Real.one_le_exp hx
  have hEpos : 0 < Real.exp (ρ * t) := Real.exp_pos _
  have hr2 : t ^ 2 * ρ ^ 2 ≤ 2 * Real.exp (ρ * t) := by nlinarith [hq]
  have hr3 : t ^ 2 ≤ 2 * (Real.exp (ρ * t) / ρ ^ 2) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [hr2]
  have h6 : (2 + t) ^ 2 ≤ 6 + 3 * t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  have h8 : 6 / ρ ^ 2 * Real.exp (ρ * t) = 6 * (Real.exp (ρ * t) / ρ ^ 2) := by ring
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hEpos]
  nlinarith [hr3, h6, h8, hE1]

/-- Exponential decay beats a polynomial weight: for a positive rate and a nonnegative
constant, `Kc (2 + t)^2 e^{-ρ t} < ε` for all large `t`. -/
private theorem rBandArgs_threshold (ρ Kc ε : ℝ) (hρ : 0 < ρ) (hKc : 0 ≤ Kc) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, M ≤ t → Kc * (2 + t) ^ 2 * Real.exp (-(ρ * t)) < ε := by
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have hlim : Tendsto (fun t : ℝ => Kc * (6 + 6 / (ρ / 2) ^ 2) * Real.exp (-((ρ / 2) * t)))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-((ρ / 2) * t))) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hρ2)
    have h2 := h1.const_mul (Kc * (6 + 6 / (ρ / 2) ^ 2))
    rwa [mul_zero] at h2
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max M 0, le_max_right _ _, fun t ht => ?_⟩
  have ht' : M ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
  have hsplit : Real.exp (-(ρ * t)) = Real.exp (-((ρ / 2) * t)) * Real.exp (-((ρ / 2) * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE : 0 ≤ Real.exp (-((ρ / 2) * t)) := (Real.exp_pos _).le
  have hp := rBandArgs_sq_mul_exp_le (ρ / 2) t hρ2 ht0
  calc Kc * (2 + t) ^ 2 * Real.exp (-(ρ * t))
      = Kc * ((2 + t) ^ 2 * Real.exp (-((ρ / 2) * t))) * Real.exp (-((ρ / 2) * t)) := by
        rw [hsplit]; ring
    _ ≤ Kc * (6 + 6 / (ρ / 2) ^ 2) * Real.exp (-((ρ / 2) * t)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hKc) hE
    _ < ε := hM t ht'

/-- The complex logarithm of `1 + z` is at most `5` in norm when `‖z‖ ≤ 3/32`: its real part is
the logarithm of a modulus in `[29/32, 35/32]`, and its imaginary part is an argument. -/
private theorem rBandArgs_norm_log_one_add_le (z : ℂ) (hz : ‖z‖ ≤ 3 / 32) :
    ‖Complex.log (1 + z)‖ ≤ 5 := by
  have hup := norm_add_le (1 : ℂ) z
  have hlow := norm_add_le (1 + z) (-z)
  have e : (1 + z) + -z = 1 := by ring
  rw [e, norm_one, norm_neg] at hlow
  rw [norm_one] at hup
  have hpos : 0 < ‖(1 + z : ℂ)‖ := by linarith
  have hre : |(Complex.log (1 + z)).re| ≤ 1 := by
    rw [Complex.log_re, abs_le]
    constructor
    · have h1 := Real.one_sub_inv_le_log_of_pos hpos
      have h2 : ‖(1 + z : ℂ)‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hpos (by norm_num)]
        linarith
      linarith
    · have h1 := Real.log_le_sub_one_of_pos hpos
      linarith
  have him : |(Complex.log (1 + z)).im| ≤ 4 := by
    rw [Complex.log_im]
    exact (Complex.abs_arg_le_pi _).trans Real.pi_le_four
  have hnorm := Complex.norm_le_abs_re_add_abs_im (Complex.log (1 + z))
  linarith

/-- The norm of a node logarithm: when the coefficients of the node vanish before `j`, the scales
from `j` on have modulus at most `B`, and the background is at most `bg`, the node logarithm is
at most `(Σ_v |c_v|) B + bg`. -/
private theorem rBandArgs_norm_nodeScaleLog_le (E : FlagChartExtension D) (u j : Fin m)
    (x : ComplexSpace (n + k)) (B bg : ℝ)
    (hzero : ∀ v : Fin m, v < j → F.coefficient u v = 0)
    (hZ : ∀ v : Fin m, j ≤ v → ‖flagScales E x v‖ ≤ B)
    (hbg : ‖E.background (complexOrdinaryPart x) u‖ ≤ bg) :
    ‖nodeScaleLog E u x‖ ≤ (∑ v : Fin m, |F.coefficient u v|) * B + bg := by
  unfold nodeScaleLog
  refine (norm_add_le _ _).trans (add_le_add ?_ hbg)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hv : v < j
  · rw [hzero v hv]; simp
  · exact mul_le_mul_of_nonneg_left (hZ v (not_lt.1 hv)) (abs_nonneg _)

/-- The modulus of a complex exponential with a real-divided exponent. -/
private theorem rBandArgs_norm_exp_div_natCast (s : ℂ) (N : ℕ) :
    ‖Complex.exp (s / N)‖ = Real.exp (s.re / N) := by
  rw [Complex.norm_exp, Complex.div_natCast_re]

/-- Comparison of `exp (s / N)` with `exp (A / N) e^{-c r}` when `s ≤ A - ρ r` and `c = ρ / N`. -/
private theorem rBandArgs_exp_div_le (s A ρ c r : ℝ) (N : ℕ) (hN : 0 < N) (hc : c = ρ / N)
    (h : s ≤ A - ρ * r) : Real.exp (s / N) ≤ Real.exp (A / N) * Real.exp (-(c * r)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : s / N ≤ (A - ρ * r) / N := by gcongr
  have h2 : (A - ρ * r) / N = A / N + -(c * r) := by rw [hc]; ring
  linarith

/-- For a primary inner clock with `r < l` (so `r = s`), at the band `j = r`: at inputs with the fringe estimates of the band
(later real parts at most `r/sw + 1`, own real part within `1` of `r`, scales from `j` on of modulus at most `(2 + r)²`,
dependent logarithms from `j` on of imaginary part at most `5/2`), geometric point in the middle room and inner clock in the
inner room, the small arguments at the geometric point lie in the ball of radius `X.radius / 2` and the two profile ratios
are at most `Cz e^{-cz r}`, beyond a threshold `Mz` of `r`.

Proof sketch: write `λ := innerLiftedLog`, `Λ := outerLiftedLog` (`LiftedArgs.lean`); by `additiveSmallArgs_geomPoint_lifted`
(`LiftedArgsPoint.lean`) the arguments are `liftedChargeArguments d λ Λ`. On the middle room `‖Θ_Q‖, ‖Θ_q‖ ≤ 3/32`, so
`|log (1 + Θ)| ≤ 1/8` (`Complex.norm_log_one_add_le` or the compact bound of `PrefixBallInfiniteInner.lean`).
(1) `Re Λ ≥ (3/4) F_{ij} r − C₁` (`outerLeadLog_re_lower`, `OuterLeadLower.lean`, at `j = s`: `r < l` gives `s < l`, hence
`r = s` by `inner_retirement_order_local`), `Re (Λ − λ) ≥ (3/4)(F_i − F_l)_j r − C₂` (`ratioLeadLog_re_lower`,
`RatioLeadLower.lean`). (2) `‖Λ‖, ‖λ‖ ≤ C₃ (2 + r)²`: `outerLeadLog = log A₀ + bg_i + Σ_{v ≥ j} F_{iv} Z_v` and the same for `l`
(rows vanish before `j`; `‖Z_v‖ ≤ (2 + r)²`; backgrounds bounded on the closed `3/2` ball). (3) Components `0`–`3`:
`‖ζ₀‖ = e^{-Re(Λ−λ)/d}`, `‖ζ₁‖ = ‖ζ₀‖ ‖Λ − λ‖`, `‖ζ₂‖ = e^{-Re Λ/d} ‖Λ‖`, `‖ζ₃‖ = e^{-Re Λ/d} ‖λ‖` (`Complex.norm_exp`), each at most
`C (2 + r)² e^{-c r}`, hence `< X.radius / 2` for `r ≥ Mz` and `max ‖ζ₀‖ ‖ζ₁‖ ≤ Cz e^{-cz r}` with `cz := (3/(8d))(F_i − F_l)_j`
(absorb `(2 + r)²` into `e^{(3/(8d))(F_i−F_l)_j r}`). (4) Component `4`: `λ = Complex.log q` (`innerLiftedLog_eq_log`, `InnerLiftedPrincipal.lean`; `l ≥ j` is dependent), so
`ζ₄ = e^{-λ/d} λ = chargePower d (-1) q · log q` (`chargePower`, `Complex.cpow_def_of_ne_zero`) and
`‖ζ₄‖ < X.radius / 2` (`norm_chargePower_neg_log_lt`, `InnerArgSmall.lean`). Sup norm (`pi_norm_lt_iff`). Source: `06-additive.tex:1316–1335,1385–1400`. -/
theorem additive_rBand_smallArgs (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) (sign : Bool)
    (hrl : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) < (primaryLead (G.primary r0)).val)
    (j : Fin m) (hj : j.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0)))) :
    ∃ Mz Cz cz : ℝ, 0 < cz ∧ ∀ (r sw : ℝ) (y : ComplexSpace (n + k)), 0 < sw →
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight ≤ sw →
      Mz ≤ r →
      complexOrdinaryPart y ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      additiveGeomPoint hmodel X G y ∈ additiveGeomMidRoom hmodel X G →
      (∀ l : Fin m, j < l → |(flagScales (additiveChartExtension G) y l).re| ≤ r / sw + 1) →
      r - 1 ≤ (flagScales (additiveChartExtension G) y j).re →
      (∀ v : Fin m, j ≤ v → ‖flagScales (additiveChartExtension G) y v‖ ≤ (2 + r) ^ 2) →
      (∀ l : Fin m, j ≤ l → l ∉ Set.range F.freeNode →
        |(nodeScaleLog (additiveChartExtension G) l y).im| ≤ 5 / 2) →
      chartClock0Val G y ∈ additiveInnerRoom X.threshold X.angle sign →
      ‖additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G y)‖ < X.radius / 2 ∧
      max ‖additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G y) 0‖
          ‖additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G y) 1‖ ≤ Cz * Real.exp (-(cz * r)) := by
  -- The retirement order identifies the first index of the outer row with `j`.
  obtain ⟨-, -, -, hsr, hreq⟩ := inner_retirement_order_local hmodel G hc
  have hs_lt : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) <
      (primaryLead (G.primary r0)).val := lt_of_le_of_lt hsr hrl
  have hjs : j.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
    rw [hj]; exact hreq hs_lt
  have hjl : j < primaryLead (G.primary r0) :=
    Fin.lt_def.2 (by rw [hj]; exact hrl)
  obtain ⟨hδpos, C₀, hC₀⟩ := ratioLeadLog_re_lower hmodel X G word R' hc j hj
  obtain ⟨hfipos, C₁, hC₁⟩ := outerLeadLog_re_lower hmodel X G word R' j hjs
  have hdep := (dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r0))).2
  have hNpos : 0 < X.denominator := X.denominator_pos
  have hNr : (0 : ℝ) < (X.denominator : ℝ) := Nat.cast_pos.mpr hNpos
  have hR2 : 0 < X.radius / 2 := half_pos X.radius_positive
  set i := additiveOuterLeadNode hmodel G with hi_def
  set l := primaryLead (G.primary r0) with hl_def
  set δ0 := (F.coefficient i - F.coefficient l) j with hδ0_def
  set fi := F.coefficient i j with hfi_def
  -- Coefficients vanish below the index `j`.
  have hzeroI : ∀ v : Fin m, v < j → F.coefficient i v = 0 := by
    intro v hv
    have hlt : v.val < flagFirstIndex (F.coefficient i) := by
      rw [← hjs]; exact Fin.lt_def.1 hv
    simpa using flagFirstIndex_zero_of_lt_local v.isLt hlt
  have hzeroL : ∀ v : Fin m, v < j → F.coefficient l v = 0 := by
    intro v hv
    have hlt : v.val < flagFirstIndex (F.coefficient l) :=
      lt_trans (Fin.lt_def.1 (lt_trans hv hjl)) hdep
    simpa using flagFirstIndex_zero_of_lt_local v.isLt hlt
  -- Rates and constants, all independent of the input.
  obtain ⟨cA, hcA⟩ : ∃ x : ℝ, x = 3 / 4 * δ0 / (X.denominator : ℝ) := ⟨_, rfl⟩
  obtain ⟨cB, hcB⟩ : ∃ x : ℝ, x = 3 / 4 * fi / (X.denominator : ℝ) := ⟨_, rfl⟩
  have hcA_pos : 0 < cA := by rw [hcA]; exact div_pos (mul_pos (by norm_num) hδpos) hNr
  have hcB_pos : 0 < cB := by rw [hcB]; exact div_pos (mul_pos (by norm_num) hfipos) hNr
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = min cA cB := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; exact lt_min hcA_pos hcB_pos
  have hρA : ρ ≤ cA := by rw [hρ]; exact min_le_left _ _
  have hρB : ρ ≤ cB := by rw [hρ]; exact min_le_right _ _
  obtain ⟨cz, hcz⟩ : ∃ x : ℝ, x = cA / 2 := ⟨_, rfl⟩
  have hczpos : 0 < cz := by rw [hcz]; exact half_pos hcA_pos
  have hcA2 : cA = 2 * cz := by rw [hcz]; ring
  obtain ⟨Si, hSi⟩ : ∃ x : ℝ, x = ∑ v : Fin m, |F.coefficient i v| := ⟨_, rfl⟩
  obtain ⟨Sl, hSl⟩ : ∃ x : ℝ, x = ∑ v : Fin m, |F.coefficient l v| := ⟨_, rfl⟩
  have hSi0 : 0 ≤ Si := by rw [hSi]; exact Finset.sum_nonneg fun v _ => abs_nonneg _
  have hSl0 : 0 ≤ Sl := by rw [hSl]; exact Finset.sum_nonneg fun v _ => abs_nonneg _
  obtain ⟨Bg, hBg⟩ : ∃ x : ℝ, x = D.backgroundBound + 1 := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ x : ℝ, x = |Real.log (additiveOuterLeadCoeff hmodel G)| +
      |Real.log ((G.primary r0).coefficient l)| + Si + Sl + 2 * (|Bg| + 5) := ⟨_, rfl⟩
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    have := abs_nonneg (Real.log (additiveOuterLeadCoeff hmodel G))
    have := abs_nonneg (Real.log ((G.primary r0).coefficient l))
    have := abs_nonneg Bg
    linarith
  obtain ⟨E0, hE0⟩ : ∃ x : ℝ, x = Real.exp ((C₀ + 10) / (X.denominator : ℝ)) := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ x : ℝ, x = Real.exp ((C₁ + 5) / (X.denominator : ℝ)) := ⟨_, rfl⟩
  have hE0pos : 0 < E0 := by rw [hE0]; exact Real.exp_pos _
  have hE2pos : 0 < E2 := by rw [hE2]; exact Real.exp_pos _
  obtain ⟨Kc, hKc⟩ : ∃ x : ℝ, x = E0 + 2 * C₃ * E0 + E2 * C₃ := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by
    rw [hKc]
    have h1 : 0 ≤ 2 * C₃ * E0 := mul_nonneg (mul_nonneg (by norm_num) hC₃0) hE0pos.le
    have h2 : 0 ≤ E2 * C₃ := mul_nonneg hE2pos.le hC₃0
    linarith
  have hE0Kc : E0 ≤ Kc := by
    rw [hKc]
    have h1 : 0 ≤ 2 * C₃ * E0 := mul_nonneg (mul_nonneg (by norm_num) hC₃0) hE0pos.le
    have h2 : 0 ≤ E2 * C₃ := mul_nonneg hE2pos.le hC₃0
    linarith
  have h2C : 2 * C₃ * E0 ≤ Kc := by
    rw [hKc]
    have h2 : 0 ≤ E2 * C₃ := mul_nonneg hE2pos.le hC₃0
    linarith
  have hEC : E2 * C₃ ≤ Kc := by
    rw [hKc]
    have h1 : 0 ≤ 2 * C₃ * E0 := mul_nonneg (mul_nonneg (by norm_num) hC₃0) hE0pos.le
    linarith
  obtain ⟨Mz, hMz0, hMz⟩ := rBandArgs_threshold ρ Kc (X.radius / 2) hρpos hKc0 hR2
  obtain ⟨Cz, hCz⟩ : ∃ x : ℝ, x = E0 * (1 + 2 * C₃ * (6 + 6 / cz ^ 2)) := ⟨_, rfl⟩
  refine ⟨Mz, Cz, cz, hczpos, ?_⟩
  intro r sw y hsw hsw_min hMr hy hmid hLbd hRj hV hIm hinner
  have hr0 : 0 ≤ r := le_trans hMz0 hMr
  have hw1 : 1 ≤ (2 + r) ^ 2 := one_le_pow₀ (by linarith)
  have hs0 : 0 ≤ (2 + r) ^ 2 := by positivity
  -- Background bounds on the ordinary ball.
  have hyT : complexOrdinaryPart y ∈ additiveOrdTarget X G :=
    ball_four_additiveOrdRadius_subset X G
      (Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hy)
  have hbg : ∀ u : Fin m, ‖(additiveChartExtension G).background (complexOrdinaryPart y) u‖ ≤ Bg := by
    intro u; rw [hBg]; exact (hyT.2.1 u).le
  -- The middle room bounds the two correction terms, so their logarithms are small.
  obtain ⟨-, hΘQ, hΘq, -⟩ := hmid
  have hLQ : ‖Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G y))‖ ≤ 5 :=
    rBandArgs_norm_log_one_add_le _ (by linarith)
  have hLq : ‖Complex.log (1 + additiveThetaInner G (additiveGeomPoint hmodel X G y))‖ ≤ 5 :=
    rBandArgs_norm_log_one_add_le _ (by linarith)
  -- The inner clock is its principal logarithm.
  have hIm' : |(nodeScaleLog (additiveChartExtension G) l y).im| ≤ 5 / 2 :=
    hIm l (le_of_lt hjl) (primaryLead_not_free_local (G.primary r0))
  have hlam0 : innerLiftedLog hmodel X G r0 y = Complex.log (chartClock0Val G y) :=
    innerLiftedLog_eq_log hmodel X G hc y hIm' hΘq
  -- Real parts.
  have hReLam : 3 / 4 * fi * r - C₁ - 5 ≤ (outerLiftedLog hmodel X G y).re := by
    have h := hC₁ r sw y hsw hsw_min hr0 hy hLbd hRj
    have hQ := abs_le.1 ((Complex.abs_re_le_norm _).trans hLQ)
    unfold outerLiftedLog
    rw [Complex.add_re]
    linarith [h, hQ.1]
  have hReDiff : 3 / 4 * δ0 * r - (C₀ + 10) ≤
      (outerLiftedLog hmodel X G y - innerLiftedLog hmodel X G r0 y).re := by
    have h := hC₀ r sw y hsw hsw_min hr0 hy hLbd hRj
    have hQ := abs_le.1 ((Complex.abs_re_le_norm _).trans hLQ)
    have hq := abs_le.1 ((Complex.abs_re_le_norm _).trans hLq)
    unfold outerLiftedLog innerLiftedLog
    simp only [Complex.sub_re, Complex.add_re] at h ⊢
    linarith [h, hQ.1, hq.2]
  -- Norm bounds on the lifted logarithms.
  have hLamN : ‖outerLiftedLog hmodel X G y‖ ≤ C₃ * (2 + r) ^ 2 := by
    have hN := rBandArgs_norm_nodeScaleLog_le (additiveChartExtension G) i j y ((2 + r) ^ 2) Bg
      hzeroI hV (hbg i)
    rw [← hSi] at hN
    have hA : ‖((Real.log (additiveOuterLeadCoeff hmodel G) : ℝ) : ℂ)‖ =
        |Real.log (additiveOuterLeadCoeff hmodel G)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hOL : outerLiftedLog hmodel X G y =
        ((Real.log (additiveOuterLeadCoeff hmodel G) : ℝ) : ℂ) +
          nodeScaleLog (additiveChartExtension G) i y +
          Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G y)) := rfl
    rw [hOL]
    refine (norm_add₃_le).trans ?_
    have hp1 : |Real.log (additiveOuterLeadCoeff hmodel G)| ≤
        |Real.log (additiveOuterLeadCoeff hmodel G)| * (2 + r) ^ 2 :=
      le_mul_of_one_le_right (abs_nonneg _) hw1
    have hp2 : 0 ≤ |Real.log ((G.primary r0).coefficient l)| * (2 + r) ^ 2 :=
      mul_nonneg (abs_nonneg _) hs0
    have hp3 : 0 ≤ Sl * (2 + r) ^ 2 := mul_nonneg hSl0 hs0
    have hp4 : 0 ≤ |Bg| * (2 + r) ^ 2 := mul_nonneg (abs_nonneg _) hs0
    have hp5 : |Bg| ≤ |Bg| * (2 + r) ^ 2 := le_mul_of_one_le_right (abs_nonneg _) hw1
    have hp6 : 2 * (|Bg| + 5) ≤ 2 * (|Bg| + 5) * (2 + r) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hw1
    rw [hC₃]
    linarith [le_abs_self Bg, abs_nonneg Bg]
  have hlamN : ‖innerLiftedLog hmodel X G r0 y‖ ≤ C₃ * (2 + r) ^ 2 := by
    have hN := rBandArgs_norm_nodeScaleLog_le (additiveChartExtension G) l j y ((2 + r) ^ 2) Bg
      hzeroL hV (hbg l)
    rw [← hSl] at hN
    have hA : ‖((Real.log ((G.primary r0).coefficient l) : ℝ) : ℂ)‖ =
        |Real.log ((G.primary r0).coefficient l)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hIL : innerLiftedLog hmodel X G r0 y =
        ((Real.log ((G.primary r0).coefficient l) : ℝ) : ℂ) +
          nodeScaleLog (additiveChartExtension G) l y +
          Complex.log (1 + additiveThetaInner G (additiveGeomPoint hmodel X G y)) := rfl
    rw [hIL]
    refine (norm_add₃_le).trans ?_
    have hp1 : |Real.log ((G.primary r0).coefficient l)| ≤
        |Real.log ((G.primary r0).coefficient l)| * (2 + r) ^ 2 :=
      le_mul_of_one_le_right (abs_nonneg _) hw1
    have hp2 : 0 ≤ |Real.log (additiveOuterLeadCoeff hmodel G)| * (2 + r) ^ 2 :=
      mul_nonneg (abs_nonneg _) hs0
    have hp3 : 0 ≤ Si * (2 + r) ^ 2 := mul_nonneg hSi0 hs0
    have hp4 : 0 ≤ |Bg| * (2 + r) ^ 2 := mul_nonneg (abs_nonneg _) hs0
    have hp5 : |Bg| ≤ |Bg| * (2 + r) ^ 2 := le_mul_of_one_le_right (abs_nonneg _) hw1
    have hp6 : 2 * (|Bg| + 5) ≤ 2 * (|Bg| + 5) * (2 + r) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hw1
    rw [hC₃]
    linarith [le_abs_self Bg, abs_nonneg Bg]
  -- Lift the small arguments and generalize the two lifted logarithms.
  rw [additiveSmallArgs_geomPoint_lifted hmodel X G hc y]
  generalize hLam : outerLiftedLog hmodel X G y = Lam at hReLam hReDiff hLamN ⊢
  generalize hlamdef : innerLiftedLog hmodel X G r0 y = lam at hReDiff hlamN hlam0 ⊢
  rw [Complex.sub_re] at hReDiff
  have hWA : Real.exp (-(cA * r)) ≤ Real.exp (-(ρ * r)) :=
    Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right hρA hr0; linarith)
  have hWB : Real.exp (-(cB * r)) ≤ Real.exp (-(ρ * r)) :=
    Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right hρB hr0; linarith)
  have hW0 : 0 ≤ Real.exp (-(ρ * r)) := (Real.exp_pos _).le
  -- Components 0 and 1: the ratio exponent.
  have e0 : ‖Complex.exp ((lam - Lam) / (X.denominator : ℂ))‖ ≤ E0 * Real.exp (-(cA * r)) := by
    rw [rBandArgs_norm_exp_div_natCast, Complex.sub_re, hE0]
    exact rBandArgs_exp_div_le (lam.re - Lam.re) (C₀ + 10) (3 / 4 * δ0) cA r X.denominator
      hNpos hcA (by linarith [hReDiff])
  have hdiffn : ‖Lam - lam‖ ≤ 2 * C₃ * (2 + r) ^ 2 :=
    (norm_sub_le _ _).trans (by linarith [hLamN, hlamN])
  have e1 : ‖Complex.exp ((lam - Lam) / (X.denominator : ℂ)) * (Lam - lam)‖ ≤
      (E0 * Real.exp (-(cA * r))) * (2 * C₃ * (2 + r) ^ 2) := by
    rw [norm_mul]
    exact mul_le_mul e0 hdiffn (norm_nonneg _) (mul_pos hE0pos (Real.exp_pos _)).le
  -- Components 2 and 3: the outer exponent.
  have ef : Real.exp (-Lam.re / (X.denominator : ℝ)) ≤
      E2 * Real.exp (-(cB * r)) := by
    rw [hE2]
    exact rBandArgs_exp_div_le (-Lam.re) (C₁ + 5) (3 / 4 * fi) cB r X.denominator
      hNpos hcB (by linarith [hReLam])
  have e2 : ‖Complex.exp (-Lam / (X.denominator : ℂ)) * Lam‖ ≤
      (E2 * Real.exp (-(cB * r))) * (C₃ * (2 + r) ^ 2) := by
    rw [norm_mul, rBandArgs_norm_exp_div_natCast, Complex.neg_re]
    exact mul_le_mul ef hLamN (norm_nonneg _) (mul_pos hE2pos (Real.exp_pos _)).le
  have e3 : ‖Complex.exp (-Lam / (X.denominator : ℂ)) * lam‖ ≤
      (E2 * Real.exp (-(cB * r))) * (C₃ * (2 + r) ^ 2) := by
    rw [norm_mul, rBandArgs_norm_exp_div_natCast, Complex.neg_re]
    exact mul_le_mul ef hlamN (norm_nonneg _) (mul_pos hE2pos (Real.exp_pos _)).le
  -- Uniform bounds with the common rate `ρ`.
  have b0 : ‖Complex.exp ((lam - Lam) / (X.denominator : ℂ))‖ ≤
      Kc * (2 + r) ^ 2 * Real.exp (-(ρ * r)) := by
    have hK1 : E0 ≤ Kc * (2 + r) ^ 2 := le_trans hE0Kc (le_mul_of_one_le_right hKc0 hw1)
    calc ‖Complex.exp ((lam - Lam) / (X.denominator : ℂ))‖ ≤ E0 * Real.exp (-(cA * r)) := e0
      _ ≤ E0 * Real.exp (-(ρ * r)) := mul_le_mul_of_nonneg_left hWA hE0pos.le
      _ ≤ Kc * (2 + r) ^ 2 * Real.exp (-(ρ * r)) := mul_le_mul_of_nonneg_right hK1 hW0
  have b1 : ‖Complex.exp ((lam - Lam) / (X.denominator : ℂ)) * (Lam - lam)‖ ≤
      Kc * (2 + r) ^ 2 * Real.exp (-(ρ * r)) := by
    calc _ ≤ (E0 * Real.exp (-(cA * r))) * (2 * C₃ * (2 + r) ^ 2) := e1
      _ ≤ (E0 * Real.exp (-(ρ * r))) * (2 * C₃ * (2 + r) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWA hE0pos.le)
            (mul_nonneg (mul_nonneg (by norm_num) hC₃0) hs0)
      _ = (2 * C₃ * E0) * ((2 + r) ^ 2 * Real.exp (-(ρ * r))) := by ring
      _ ≤ Kc * ((2 + r) ^ 2 * Real.exp (-(ρ * r))) :=
          mul_le_mul_of_nonneg_right h2C (by positivity)
      _ = Kc * (2 + r) ^ 2 * Real.exp (-(ρ * r)) := by ring
  have b2 : ‖Complex.exp (-Lam / (X.denominator : ℂ)) * Lam‖ ≤
      Kc * (2 + r) ^ 2 * Real.exp (-(ρ * r)) := by
    calc _ ≤ (E2 * Real.exp (-(cB * r))) * (C₃ * (2 + r) ^ 2) := e2
      _ ≤ (E2 * Real.exp (-(ρ * r))) * (C₃ * (2 + r) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWB hE2pos.le)
            (mul_nonneg hC₃0 hs0)
      _ = (E2 * C₃) * ((2 + r) ^ 2 * Real.exp (-(ρ * r))) := by ring
      _ ≤ Kc * ((2 + r) ^ 2 * Real.exp (-(ρ * r))) :=
          mul_le_mul_of_nonneg_right hEC (by positivity)
      _ = Kc * (2 + r) ^ 2 * Real.exp (-(ρ * r)) := by ring
  have b3 : ‖Complex.exp (-Lam / (X.denominator : ℂ)) * lam‖ ≤
      Kc * (2 + r) ^ 2 * Real.exp (-(ρ * r)) := by
    calc _ ≤ (E2 * Real.exp (-(cB * r))) * (C₃ * (2 + r) ^ 2) := e3
      _ ≤ (E2 * Real.exp (-(ρ * r))) * (C₃ * (2 + r) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWB hE2pos.le)
            (mul_nonneg hC₃0 hs0)
      _ = (E2 * C₃) * ((2 + r) ^ 2 * Real.exp (-(ρ * r))) := by ring
      _ ≤ Kc * ((2 + r) ^ 2 * Real.exp (-(ρ * r))) :=
          mul_le_mul_of_nonneg_right hEC (by positivity)
      _ = Kc * (2 + r) ^ 2 * Real.exp (-(ρ * r)) := by ring
  -- The bounds with the rate `cz = cA / 2` for the sup of the first two components.
  have hV1 : Real.exp (-(cz * r)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have := mul_nonneg hczpos.le hr0; linarith)
  have hV0 : 0 ≤ Real.exp (-(cz * r)) := (Real.exp_pos _).le
  have hsplitA : Real.exp (-(cA * r)) = Real.exp (-(cz * r)) * Real.exp (-(cz * r)) := by
    rw [← Real.exp_add]; congr 1; rw [hcA2]; ring
  have hAV : Real.exp (-(cA * r)) ≤ Real.exp (-(cz * r)) := by
    rw [hsplitA]; exact mul_le_of_le_one_left hV0 hV1
  have hQ := rBandArgs_sq_mul_exp_le cz r hczpos hr0
  have hfac : 1 ≤ 1 + 2 * C₃ * (6 + 6 / cz ^ 2) := by
    have : 0 ≤ 2 * C₃ * (6 + 6 / cz ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) hC₃0) (by positivity)
    linarith
  have hE0Cz : E0 ≤ Cz := by
    rw [hCz]; exact le_mul_of_one_le_right hE0pos.le hfac
  have hCzV : 0 ≤ Cz * Real.exp (-(cz * r)) := mul_nonneg (by linarith [hE0pos]) hV0
  have c0 : ‖Complex.exp ((lam - Lam) / (X.denominator : ℂ))‖ ≤ Cz * Real.exp (-(cz * r)) :=
    calc _ ≤ E0 * Real.exp (-(cA * r)) := e0
      _ ≤ E0 * Real.exp (-(cz * r)) := mul_le_mul_of_nonneg_left hAV hE0pos.le
      _ ≤ Cz * Real.exp (-(cz * r)) := mul_le_mul_of_nonneg_right hE0Cz hV0
  have c1 : ‖Complex.exp ((lam - Lam) / (X.denominator : ℂ)) * (Lam - lam)‖ ≤
      Cz * Real.exp (-(cz * r)) := by
    have hEC2 : E0 * 2 * C₃ * (6 + 6 / cz ^ 2) ≤ Cz := by
      have e : E0 * (1 + 2 * C₃ * (6 + 6 / cz ^ 2)) =
          E0 * 2 * C₃ * (6 + 6 / cz ^ 2) + E0 := by ring
      rw [hCz, e]
      linarith [hE0pos]
    calc _ ≤ (E0 * Real.exp (-(cA * r))) * (2 * C₃ * (2 + r) ^ 2) := e1
      _ = (E0 * 2 * C₃) * (Real.exp (-(cz * r)) * Real.exp (-(cz * r)) * (2 + r) ^ 2) := by
          rw [hsplitA]; ring
      _ ≤ (E0 * 2 * C₃) * ((6 + 6 / cz ^ 2) * Real.exp (-(cz * r))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hE0pos.le (by norm_num))
            hC₃0)
          linarith [mul_le_mul_of_nonneg_right hQ hV0]
      _ = (E0 * 2 * C₃ * (6 + 6 / cz ^ 2)) * Real.exp (-(cz * r)) := by ring
      _ ≤ Cz * Real.exp (-(cz * r)) := mul_le_mul_of_nonneg_right hEC2 hV0
  -- Component 4 depends only on the inner clock, where the logarithm is principal.
  have hcomp4 : ‖Complex.exp (-lam / (X.denominator : ℂ)) * lam‖ < X.radius / 2 := by
    have hq0 : chartClock0Val G y ≠ 0 := by
      intro h0
      have h1 := hinner.1
      rw [h0, Complex.zero_re] at h1
      linarith [X.threshold_large]
    have hpow : Complex.exp (-Complex.log (chartClock0Val G y) / (X.denominator : ℂ)) =
        chargePower X.denominator (-1) (chartClock0Val G y) := by
      unfold chargePower
      rw [Complex.cpow_def_of_ne_zero hq0]
      congr 1
      push_cast
      ring
    rw [hlam0, hpow]
    exact norm_chargePower_neg_log_lt X sign hinner
  refine ⟨(pi_norm_lt_iff hR2).2 fun k => ?_, max_le ?_ ?_⟩
  · fin_cases k
    · exact lt_of_le_of_lt b0 (hMz r hMr)
    · exact lt_of_le_of_lt b1 (hMz r hMr)
    · exact lt_of_le_of_lt b2 (hMz r hMr)
    · exact lt_of_le_of_lt b3 (hMz r hMr)
    · exact hcomp4
  · exact c0
  · exact c1

end Hilbert16.AdditiveA
