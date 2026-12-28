import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomArguments
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ScaleNodeLog
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ThetaQPoint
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
/-! # The outer clock as its leading term times a unit -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The exponential of the real logarithm of a positive real number is that number. -/
private lemma exp_ofReal_log_pos {c : ℝ} (hc : 0 < c) :
    Complex.exp (Real.log c : ℂ) = (c : ℂ) := by
  rw [← Complex.ofReal_exp, Real.exp_log hc]

/-- One term of the outer clock expansion, written against a general primary combination `P`
with leading index `i`: the scaled flag value `c_u Z_u` times the inverse of the leading term
`c_i Z_i` equals the indicator of `u = i` plus the normalized term of a later index. -/
private lemma outerUnit_term_gen (E : FlagChartExtension D) (P : PrimaryCombination D)
    (i : Fin m) (hi0 : 0 < P.coefficient i) (hlead : ∀ j, j < i → P.coefficient j = 0)
    (x : ComplexSpace (n + k)) (u : Fin m) :
    ((P.coefficient u : ℝ) : ℂ) * flagScales E x u *
        Complex.exp (-((Real.log (P.coefficient i) : ℂ) + nodeScaleLog E i x)) =
      (if u = i then 1 else 0) +
        (if i < u ∧ P.coefficient u ≠ 0 then
          ((P.coefficient u / P.coefficient i : ℝ) : ℂ) *
            Complex.exp (nodeScaleLog E u x - nodeScaleLog E i x)
        else 0) := by
  rw [neg_add, Complex.exp_add, Complex.exp_neg (Real.log (P.coefficient i) : ℂ),
    exp_ofReal_log_pos hi0]
  rcases lt_trichotomy u i with hui | huv | hiu
  · rw [if_neg (ne_of_lt hui),
      if_neg (show ¬(i < u ∧ P.coefficient u ≠ 0) from fun h => lt_asymm hui h.1),
      hlead u hui]
    simp
  · rw [huv, if_pos (rfl : i = i),
      if_neg (show ¬(i < i ∧ P.coefficient i ≠ 0) from fun h => lt_irrefl i h.1), add_zero,
      flagScales_eq_exp_nodeScaleLog E x (P.primary_logs i hi0.ne')]
    have hc : ((P.coefficient i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hi0.ne'
    have hcc : ((P.coefficient i : ℝ) : ℂ) * ((P.coefficient i : ℝ) : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ hc
    have h12 : Complex.exp (nodeScaleLog E i x) * Complex.exp (-nodeScaleLog E i x) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination
      (Complex.exp (nodeScaleLog E i x) * Complex.exp (-nodeScaleLog E i x)) * hcc + h12
  · by_cases hc0 : P.coefficient u = 0
    · rw [if_neg hiu.ne',
        if_neg (show ¬(i < u ∧ P.coefficient u ≠ 0) from fun h => h.2 hc0), hc0]
      simp
    · rw [if_neg hiu.ne', if_pos (show i < u ∧ P.coefficient u ≠ 0 from ⟨hiu, hc0⟩), zero_add,
        flagScales_eq_exp_nodeScaleLog E x (P.primary_logs u hc0), sub_eq_add_neg,
        Complex.exp_add]
      push_cast
      ring

/-- The `u`-th term of the normalized outer correction `Θ_Q` at a complex point. -/
private def outerUnitTerm (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (x : ComplexSpace (n + k)) (u : Fin m) : ℂ :=
  if additiveOuterLeadNode hmodel G < u ∧
      (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0 then
    ((((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u /
        additiveOuterLeadCoeff hmodel G : ℝ)) : ℂ) *
      Complex.exp (nodeScaleLog (additiveChartExtension G) u x -
        nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x)
  else 0

/-- The term-wise identity for the outer clock at a complex point. -/
private lemma outerUnit_term (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (x : ComplexSpace (n + k)) (u : Fin m) :
    ((((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u : ℝ)) : ℂ) *
        flagScales (additiveChartExtension G) x u *
        Complex.exp (-outerLeadLog hmodel G x) =
      (if u = additiveOuterLeadNode hmodel G then 1 else 0) + outerUnitTerm hmodel G x u := by
  unfold outerUnitTerm
  exact outerUnit_term_gen (additiveChartExtension G) (G.primary (additiveOuterPrimaryIndex hmodel G))
    (additiveOuterLeadNode hmodel G) (additiveOuterLeadCoeff_pos hmodel G)
    (fun j hj => (Classical.choose_spec (G.primary (additiveOuterPrimaryIndex hmodel G)).positive_leading).2 j hj)
    x u

/-- The outer correction at the geometric point is the sum of its terms plus the ordinary clock
correction times the inverse outer leading term. -/
private lemma outerUnit_theta_decomp (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) :
    additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x) =
      (∑ u : Fin m, outerUnitTerm hmodel G x u) +
        chartClock1Ord G (complexOrdinaryPart x) * Complex.exp (-outerLeadLog hmodel G x) := by
  have hf := additiveGeom_argument_formulas hmodel X G x
  dsimp only at hf
  obtain ⟨-, hZi, hB, -, -⟩ := hf
  simp only [additiveThetaQ, additiveGeomPoint]
  rw [hZi]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold outerUnitTerm
  by_cases hc : additiveOuterLeadNode hmodel G < u ∧
      (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0
  · rw [if_pos hc, if_pos hc, hB u hc.1 hc.2]
  · rw [if_neg hc, if_neg hc]

/-- At a complex point, `1 + Θ_Q` is the outer clock divided by its leading term `exp L`. -/
private lemma outerUnit_one_add_theta (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) :
    1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x) =
      chartClock1Val G x * Complex.exp (-outerLeadLog hmodel G x) := by
  have hcoef : ∀ u : Fin m, clockCoefficients_local (G.clockExpression 1) u =
      (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u := by
    intro u
    rw [additiveMap_clockExpression_one hmodel G]
    rfl
  rw [outerUnit_theta_decomp hmodel X G x, chartClock1Val_eq_sum, add_mul, Finset.sum_mul]
  simp only [hcoef]
  have hsum : ∑ u : Fin m,
      ((((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u : ℝ)) : ℂ) *
        flagScales (additiveChartExtension G) x u * Complex.exp (-outerLeadLog hmodel G x) =
      1 + ∑ u : Fin m, outerUnitTerm hmodel G x u := by
    rw [Finset.sum_congr rfl fun u _ => outerUnit_term hmodel G x u, Finset.sum_add_distrib]
    simp
  rw [hsum]
  ring

/-- The inverse of the outer leading term is `A₀⁻¹ exp (-N_i)`. -/
private lemma outerUnit_exp_neg (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (x : ComplexSpace (n + k)) :
    Complex.exp (-outerLeadLog hmodel G x) =
      ((additiveOuterLeadCoeff hmodel G : ℝ) : ℂ)⁻¹ *
        Complex.exp (-nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x) := by
  unfold outerLeadLog
  rw [neg_add, Complex.exp_add, Complex.exp_neg (Real.log (additiveOuterLeadCoeff hmodel G) : ℂ),
    exp_ofReal_log_pos (additiveOuterLeadCoeff_pos hmodel G)]

/-- The outer leading term is `A₀ exp (N_i)`. -/
private lemma outerUnit_exp_lead (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (x : ComplexSpace (n + k)) :
    Complex.exp (outerLeadLog hmodel G x) =
      ((additiveOuterLeadCoeff hmodel G : ℝ) : ℂ) *
        Complex.exp (nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x) := by
  unfold outerLeadLog
  rw [Complex.exp_add, exp_ofReal_log_pos (additiveOuterLeadCoeff_pos hmodel G)]

/-- Each term of the outer correction is bounded by its coefficient over `A₀ D₀`, under the
scale-ratio hypothesis on the later indices. -/
private lemma outerUnitTerm_norm_le (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (y : ComplexSpace (n + k)) (D₀ : ℝ) (hD₀ : 0 < D₀)
    (hratio : ∀ c' : Fin m, additiveOuterLeadNode hmodel G < c' →
      D₀ * ‖flagScales (additiveChartExtension G) y c'‖ ≤
        ‖flagScales (additiveChartExtension G) y (additiveOuterLeadNode hmodel G)‖)
    (u : Fin m) :
    ‖outerUnitTerm hmodel G y u‖ ≤
      |(G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u| /
        (additiveOuterLeadCoeff hmodel G * D₀) := by
  have hA0 := additiveOuterLeadCoeff_pos hmodel G
  unfold outerUnitTerm
  split_ifs with hc
  · obtain ⟨hiu, hcu⟩ := hc
    have hfu := flagScales_eq_exp_nodeScaleLog (additiveChartExtension G) y
      ((G.primary (additiveOuterPrimaryIndex hmodel G)).primary_logs u hcu)
    have hfi := flagScales_eq_exp_nodeScaleLog (additiveChartExtension G) y
      ((G.primary (additiveOuterPrimaryIndex hmodel G)).primary_logs
        (additiveOuterLeadNode hmodel G) hA0.ne')
    have hsplit : Complex.exp (nodeScaleLog (additiveChartExtension G) u y -
        nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) y) *
        flagScales (additiveChartExtension G) y (additiveOuterLeadNode hmodel G) =
        flagScales (additiveChartExtension G) y u := by
      rw [hfi, hfu, ← Complex.exp_add, sub_add_cancel]
    have hMpos : 0 < ‖flagScales (additiveChartExtension G) y (additiveOuterLeadNode hmodel G)‖ := by
      rw [hfi, Complex.norm_exp]
      exact Real.exp_pos _
    have hnorm : ‖Complex.exp (nodeScaleLog (additiveChartExtension G) u y -
        nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) y)‖ *
        ‖flagScales (additiveChartExtension G) y (additiveOuterLeadNode hmodel G)‖ =
        ‖flagScales (additiveChartExtension G) y u‖ := by
      rw [← norm_mul, hsplit]
    have hle : ‖Complex.exp (nodeScaleLog (additiveChartExtension G) u y -
        nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) y)‖ * D₀ ≤ 1 := by
      have h1 : (‖Complex.exp (nodeScaleLog (additiveChartExtension G) u y -
          nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) y)‖ * D₀) *
          ‖flagScales (additiveChartExtension G) y (additiveOuterLeadNode hmodel G)‖ ≤
          1 * ‖flagScales (additiveChartExtension G) y (additiveOuterLeadNode hmodel G)‖ := by
        calc _ = D₀ * (‖Complex.exp (nodeScaleLog (additiveChartExtension G) u y -
                nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) y)‖ *
                ‖flagScales (additiveChartExtension G) y (additiveOuterLeadNode hmodel G)‖) := by
              ring
          _ = D₀ * ‖flagScales (additiveChartExtension G) y u‖ := by rw [hnorm]
          _ ≤ ‖flagScales (additiveChartExtension G) y (additiveOuterLeadNode hmodel G)‖ :=
              hratio u hiu
          _ = 1 * ‖flagScales (additiveChartExtension G) y (additiveOuterLeadNode hmodel G)‖ :=
              (one_mul _).symm
      exact le_of_mul_le_mul_right h1 hMpos
    have hcoef_nonneg : 0 ≤ |(G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u| /
        additiveOuterLeadCoeff hmodel G := div_nonneg (abs_nonneg _) hA0.le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hA0]
    calc _ ≤ |(G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u| /
            additiveOuterLeadCoeff hmodel G * (1 / D₀) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀ hD₀).mpr hle) hcoef_nonneg
      _ = _ := by rw [div_mul_div_comm, mul_one]
  · simp only [norm_zero]
    exact div_nonneg (abs_nonneg _) (mul_nonneg hA0.le hD₀.le)

/-- The real number `11/4` is below `π`: otherwise `cos (11/8)` would be at most `cos (π/2) = 0`,
while `1 - (11/8)²/2 > 0` bounds it from below. -/
private lemma eleven_quarters_lt_pi : (11 / 4 : ℝ) < Real.pi := by
  by_contra h
  push_neg at h
  have hc1 := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi / 2) (y := 11 / 8)
    (by positivity) (by linarith [Real.two_le_pi]) (by linarith)
  rw [Real.cos_pi_div_two] at hc1
  have hc2 := Real.one_sub_sq_div_two_le_cos (x := 11 / 8)
  norm_num at hc2
  linarith

/-- For `1/4 < t ≤ π/2` the sine exceeds `1/7`. -/
private lemma one_seventh_lt_sin {t : ℝ} (h1 : 1 / 4 < t) (h2 : t ≤ Real.pi / 2) :
    1 / 7 < Real.sin t := by
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  rcases le_total t 1 with ht | ht
  · have hb := Real.sin_bound (x := t) (by rw [abs_of_nonneg (by linarith)]; exact ht)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t)] at hb
    have hlow := (abs_le.mp hb).1
    have ht0 : (0 : ℝ) ≤ t := by linarith
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have ht3 : t ^ 3 ≤ t := by nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht2)]
    have ht4 : t ^ 4 ≤ 1 := by nlinarith
    have ht5 : t ^ 5 ≤ t := by nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht4)]
    linarith
  · have hs : Real.sin t = Real.cos (Real.pi / 2 - t) := (Real.cos_pi_div_two_sub t).symm
    have hc := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 2 - t)
    have hx0 : 0 ≤ Real.pi / 2 - t := by linarith
    have hx1 : Real.pi / 2 - t ≤ 1 := by linarith
    have hx2 : (Real.pi / 2 - t) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hx0 (sub_nonneg.2 hx1)]
    rw [hs]
    linarith

/-- A complex number with nonnegative real part, modulus at least `7/8` and imaginary part at
most `1/8` has principal argument of absolute value at most `1/4`. -/
private lemma abs_arg_le_quarter {Q : ℂ} (hre : 0 ≤ Q.re) (hnorm : 7 / 8 ≤ ‖Q‖)
    (him : |Q.im| ≤ 1 / 8) : |Q.arg| ≤ 1 / 4 := by
  have hθ : |Q.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hre
  have hθ' := abs_le.mp hθ
  have hQpos : 0 < ‖Q‖ := by linarith
  have hsin : |Real.sin Q.arg| ≤ 1 / 7 := by
    rw [Complex.sin_arg, abs_div, abs_norm, div_le_iff₀ hQpos]
    linarith
  have hsin' := abs_le.mp hsin
  by_contra hcon
  push_neg at hcon
  rcases le_total 0 Q.arg with h0 | h0
  · rw [abs_of_nonneg h0] at hcon
    have h1 := one_seventh_lt_sin hcon hθ'.2
    linarith [hsin'.2]
  · rw [abs_of_nonpos h0] at hcon
    have h1 := one_seventh_lt_sin (t := -Q.arg) hcon (by linarith [hθ'.1])
    rw [Real.sin_neg] at h1
    linarith [hsin'.1]

/-- At an input whose scales from the outer leading node on decrease by a large factor and whose
leading scale is large, the outer correction `Θ_Q` is below `1/8`, the outer clock is its leading
term `A₀ Z_i` times `1 + Θ_Q`, with the principal logarithm `outerLeadLog + log (1 + Θ_Q)` when the
lifted phase is at most `5/2`, and its modulus is within a factor `2` of `A₀ ‖Z_i‖`.

Proof sketch: `1 + Θ_Q = Q e^{-outerLeadLog}` (`one_add_additiveThetaQ_geomPoint`, `ThetaQPoint.lean`)
and `e^{outerLeadLog} = A₀ Z_i` (`flagScales_eq_exp_nodeScaleLog`, `ScaleNodeLog.lean`; `i` is dependent,
`primaryLead_not_free_local`; `Complex.exp_add`, `Complex.exp_log` of the positive real `A₀`).
`Q = A₀ Z_i + Σ_{u > i} c_u Z_u + clock1Ord` (`chartClock1Val_eq_sum`, coefficients `c` of the outer
primary, zero before `i`), with `‖clock1Ord‖ ≤ K₁ := |clockOrdinaryPart_local (G.clockExpression 1) b| + 1`
on the ordinary ball (`additiveOrdTarget`, `ball_four_additiveOrdRadius_subset`). So
`‖Θ_Q‖ ≤ (Σ|c| ‖Z_i‖/D₀ + K₁)/(A₀ ‖Z_i‖) ≤ Σ|c|/(A₀ D₀) + K₁/(A₀ M₀) ≤ 1/16` for
`D₀ := 32 (Σ|c| + 1)/A₀ + 1`, `M₀ := 32 (K₁ + 1)/A₀ + 1`; the modulus bounds follow. Branch: `1 + Θ_Q ≠ 0`,
`Q = exp (outerLeadLog + log (1 + Θ_Q))` (`Complex.exp_add`, `Complex.exp_log`), and
`|Im (outerLeadLog + log (1 + Θ_Q))| ≤ 5/2 + |arg (1 + Θ_Q)| ≤ 5/2 + π/6 < π` (the real part of `1 + Θ_Q` is
positive and `|Im| ≤ 1/16`; `Complex.abs_arg_le_pi_div_two_iff`, or `Complex.norm_log_one_add_le`-type
bounds); conclude by `Complex.log_exp` (`Im` in `(−π, π]`). `Im outerLeadLog = Im nodeScaleLog i`
(`log A₀` real). Source: `06-additive.tex:1211–1252`. -/
theorem additive_outerUnit_of_scales (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    ∃ D₀ M₀ : ℝ, 1 ≤ D₀ ∧ 1 ≤ M₀ ∧ ∀ y : ComplexSpace (n + k),
      complexOrdinaryPart y ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      (∀ c' : Fin m, additiveOuterLeadNode hmodel G < c' →
        D₀ * ‖flagScales (additiveChartExtension G) y c'‖ ≤
          ‖flagScales (additiveChartExtension G) y (additiveOuterLeadNode hmodel G)‖) →
      M₀ ≤ ‖flagScales (additiveChartExtension G) y (additiveOuterLeadNode hmodel G)‖ →
      |(nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) y).im| ≤ 5 / 2 →
      ‖additiveThetaQ hmodel G (additiveGeomPoint hmodel X G y)‖ < 1 / 8 ∧
      chartClock1Val G y ≠ 0 ∧
      Complex.log (chartClock1Val G y) = outerLeadLog hmodel G y +
        Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G y)) ∧
      additiveOuterLeadCoeff hmodel G / 2 *
          ‖flagScales (additiveChartExtension G) y (additiveOuterLeadNode hmodel G)‖ ≤
        ‖chartClock1Val G y‖ ∧
      ‖chartClock1Val G y‖ ≤ 2 * additiveOuterLeadCoeff hmodel G *
        ‖flagScales (additiveChartExtension G) y (additiveOuterLeadNode hmodel G)‖ := by
  have hA0 : 0 < additiveOuterLeadCoeff hmodel G := additiveOuterLeadCoeff_pos hmodel G
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = ∑ u : Fin m,
      |(G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u| := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    exact Finset.sum_nonneg fun u _ => abs_nonneg _
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℝ,
      K1 = |(clockOrdinaryPart_local (G.clockExpression 1)) b| + 1 := ⟨_, rfl⟩
  have hK1 : 0 < K1 := by
    rw [hK1def]
    positivity
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℝ,
      additiveOuterLeadCoeff hmodel G * D₀ = 32 * (C + 1) + additiveOuterLeadCoeff hmodel G :=
    ⟨(32 * (C + 1) + additiveOuterLeadCoeff hmodel G) / additiveOuterLeadCoeff hmodel G, by
      field_simp⟩
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ,
      additiveOuterLeadCoeff hmodel G * M₀ = 32 * (K1 + 1) + additiveOuterLeadCoeff hmodel G :=
    ⟨(32 * (K1 + 1) + additiveOuterLeadCoeff hmodel G) / additiveOuterLeadCoeff hmodel G, by
      field_simp⟩
  have hD₀1 : 1 ≤ D₀ := le_of_mul_le_mul_left (by rw [hD₀, mul_one]; linarith) hA0
  have hM₀1 : 1 ≤ M₀ := le_of_mul_le_mul_left (by rw [hM₀, mul_one]; linarith) hA0
  refine ⟨D₀, M₀, hD₀1, hM₀1, ?_⟩
  intro y hy hratio hM hIm
  have hCc : ‖chartClock1Ord G (complexOrdinaryPart y)‖ < K1 := by
    have hR := additiveOrdRadius_pos X G
    have hyball : complexOrdinaryPart y ∈ Metric.ball (complexify b) (4 * additiveOrdRadius X G) :=
      Metric.ball_subset_ball (by linarith) hy
    rw [hK1def]
    exact (ball_four_additiveOrdRadius_subset X G hyball).2.2.2.1
  set A0 := additiveOuterLeadCoeff hmodel G with hA0def
  set i := additiveOuterLeadNode hmodel G with hidef
  set E := additiveChartExtension G with hEdef
  set cl := chartClock1Val G y with hcldef
  set L := outerLeadLog hmodel G y with hLdef
  set N0 := nodeScaleLog E i y with hN0def
  set Θ := additiveThetaQ hmodel G (additiveGeomPoint hmodel X G y) with hΘdef
  set M := ‖flagScales E y i‖ with hMdef
  have hD₀pos : 0 < D₀ := by linarith
  have hMpos : 0 < M := by linarith
  have hfi : flagScales E y i = Complex.exp N0 :=
    flagScales_eq_exp_nodeScaleLog E y
      ((G.primary (additiveOuterPrimaryIndex hmodel G)).primary_logs i hA0.ne')
  have hMN0 : ‖Complex.exp N0‖ = M := by rw [hMdef, hfi]
  have hId : 1 + Θ = cl * Complex.exp (-L) := outerUnit_one_add_theta hmodel X G y
  have hdec : Θ = (∑ u : Fin m, outerUnitTerm hmodel G y u) +
      chartClock1Ord G (complexOrdinaryPart y) * Complex.exp (-L) :=
    outerUnit_theta_decomp hmodel X G y
  have hexpNeg : Complex.exp (-L) = ((A0 : ℝ) : ℂ)⁻¹ * Complex.exp (-N0) :=
    outerUnit_exp_neg hmodel G y
  have hexpPos : Complex.exp L = ((A0 : ℝ) : ℂ) * Complex.exp N0 :=
    outerUnit_exp_lead hmodel G y
  have heL : Complex.exp (-L) * Complex.exp L = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hEN : Complex.exp (-L) * Complex.exp N0 = ((A0 : ℝ) : ℂ)⁻¹ := by
    rw [hexpNeg, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hnormE : ‖Complex.exp (-L)‖ * (A0 * M) = 1 := by
    have h1 : ‖Complex.exp (-L)‖ * M = A0⁻¹ := by
      rw [← hMN0, ← norm_mul, hEN, norm_inv, Complex.norm_real, Real.norm_of_nonneg hA0.le]
    calc ‖Complex.exp (-L)‖ * (A0 * M) = (‖Complex.exp (-L)‖ * M) * A0 := by ring
      _ = 1 := by rw [h1, inv_mul_cancel₀ hA0.ne']
  have hnormL : ‖Complex.exp L‖ = A0 * M := by
    rw [hexpPos, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA0.le, hMN0]
  have hclQ : cl = (1 + Θ) * Complex.exp L := by
    calc cl = cl * (Complex.exp (-L) * Complex.exp L) := by rw [heL, mul_one]
      _ = (cl * Complex.exp (-L)) * Complex.exp L := by ring
      _ = (1 + Θ) * Complex.exp L := by rw [hId]
  have hTerm : ∀ u : Fin m, ‖outerUnitTerm hmodel G y u‖ ≤
      |(G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u| / (A0 * D₀) :=
    fun u => outerUnitTerm_norm_le hmodel G y D₀ hD₀pos hratio u
  have hTsum : ‖∑ u : Fin m, outerUnitTerm hmodel G y u‖ ≤ C / (A0 * D₀) := by
    calc ‖∑ u : Fin m, outerUnitTerm hmodel G y u‖
        ≤ ∑ u : Fin m, ‖outerUnitTerm hmodel G y u‖ := norm_sum_le _ _
      _ ≤ ∑ u : Fin m, |(G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u| /
            (A0 * D₀) := Finset.sum_le_sum fun u _ => hTerm u
      _ = C / (A0 * D₀) := by rw [hCdef, Finset.sum_div]
  have hADpos : 0 < A0 * D₀ := mul_pos hA0 hD₀pos
  have hCb : C / (A0 * D₀) < 1 / 32 := by
    rw [div_lt_iff₀ hADpos, hD₀]
    linarith
  have hCcE : ‖chartClock1Ord G (complexOrdinaryPart y) * Complex.exp (-L)‖ < 1 / 32 := by
    rw [norm_mul]
    have hp : 0 ≤ ‖Complex.exp (-L)‖ := norm_nonneg _
    have hpos : 0 < ‖Complex.exp (-L)‖ := by
      rcases hp.lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hnormE
        norm_num at hnormE
    have hAM : 32 * (K1 + 1) + A0 ≤ A0 * M := by
      rw [← hM₀]
      exact mul_le_mul_of_nonneg_left hM hA0.le
    have h1 : ‖Complex.exp (-L)‖ * (32 * (K1 + 1) + A0) ≤ ‖Complex.exp (-L)‖ * (A0 * M) :=
      mul_le_mul_of_nonneg_left hAM hp
    rw [hnormE] at h1
    have h2 : ‖chartClock1Ord G (complexOrdinaryPart y)‖ * ‖Complex.exp (-L)‖ ≤
        K1 * ‖Complex.exp (-L)‖ :=
      mul_le_mul_of_nonneg_right hCc.le hp
    nlinarith [mul_pos hpos hA0]
  have hΘb : ‖Θ‖ < 1 / 8 := by
    have h := norm_add_le (∑ u : Fin m, outerUnitTerm hmodel G y u)
      (chartClock1Ord G (complexOrdinaryPart y) * Complex.exp (-L))
    rw [← hdec] at h
    linarith
  have hQlb : 7 / 8 ≤ ‖1 + Θ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-Θ)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith
  have hQub : ‖1 + Θ‖ ≤ 9 / 8 := by
    have h := norm_add_le (1 : ℂ) Θ
    rw [norm_one] at h
    linarith
  have hQne : 1 + Θ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hQlb
    linarith
  have hclne' : cl ≠ 0 := by
    rw [hclQ]
    exact mul_ne_zero hQne (Complex.exp_ne_zero _)
  have hre1 : 0 ≤ (1 + Θ).re := by
    have h := abs_le.mp (Complex.abs_re_le_norm Θ)
    rw [Complex.add_re, Complex.one_re]
    linarith [h.1]
  have hIm1 : |(1 + Θ).im| ≤ 1 / 8 := by
    have h := Complex.abs_im_le_norm Θ
    rw [Complex.add_im, Complex.one_im, zero_add]
    linarith
  have himlogQ : |(Complex.log (1 + Θ)).im| ≤ 1 / 4 := by
    rw [Complex.log_im]
    exact abs_arg_le_quarter hre1 hQlb hIm1
  have hImL : L.im = N0.im := by
    have hL' : L = ((Real.log A0 : ℝ) : ℂ) + N0 := rfl
    rw [hL', Complex.add_im, Complex.ofReal_im, zero_add]
  have hWre : -Real.pi < (L + Complex.log (1 + Θ)).im ∧
      (L + Complex.log (1 + Θ)).im ≤ Real.pi := by
    rw [Complex.add_im, hImL]
    have h1 := abs_le.mp hIm
    have h2 := abs_le.mp himlogQ
    have hpi := eleven_quarters_lt_pi
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hcl_exp : cl = Complex.exp (L + Complex.log (1 + Θ)) := by
    rw [Complex.exp_add, Complex.exp_log hQne, hclQ]
    ring
  have hlog : Complex.log cl = L + Complex.log (1 + Θ) := by
    rw [hcl_exp]
    exact Complex.log_exp hWre.1 hWre.2
  have hclnorm : ‖cl‖ = ‖1 + Θ‖ * (A0 * M) := by
    rw [hclQ, norm_mul, hnormL]
  have hAM0 : 0 ≤ A0 * M := mul_nonneg hA0.le hMpos.le
  refine ⟨hΘb, hclne', hlog, ?_, ?_⟩
  · rw [hclnorm]
    nlinarith [mul_le_mul_of_nonneg_right hQlb hAM0]
  · rw [hclnorm]
    nlinarith [mul_le_mul_of_nonneg_right hQub hAM0]

end Hilbert16.AdditiveA
