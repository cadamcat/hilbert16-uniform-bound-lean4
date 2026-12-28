import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Hilbert16.AdditiveA.PassageDefs
/-! # Derivative of the inverse action along an action segment -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Filter
open scoped Topology

/- Proof sketch. `inverseActionRoom` is open (strict inequalities of continuous maps), so
`W` is analytic, hence differentiable, at `p τ = (q, δ, A₀ + τ (A₁ - A₀))`, and the identity
`W p + δ q log (W p / q) = A` holds on a neighbourhood of `p τ`. The point `W (p τ) / q`
lies in `Complex.slitPlane`: with `y = A / q`, `‖W/q - y‖ ≤ ‖y‖ / 4` and
`re y > -‖y‖ / 2` (room condition divided by `‖q‖²`), so `re (W/q) > -‖W/q‖ · 0.9` and
`W/q ≠ 0`. Differentiate `s ↦ W (p s) + δ q log (W (p s) / q) = A₀ + s (A₁ - A₀)` at `τ`
(`HasDerivAt.comp` with `hasDerivAt_log`): `W' (1 + δ q / W) = A₁ - A₀`. Finally
`‖δ q / W‖ ≤ (1/64) ‖q‖ / ((3/4) ‖A‖) < 1/16`, so `1 + δ q / W ≠ 0`. -/
/-- Along an action segment inside the room, an analytic inverse action has the
derivative `(A₁ - A₀) / (1 + δ q / W)`. Source: `06-additive.tex:129–170`. -/
theorem hasDerivAt_inverseAction {W : ℂ × ℂ × ℂ → ℂ} (hW : AnalyticOnNhd ℂ W inverseActionRoom)
    (heq : ∀ p ∈ inverseActionRoom, W p + p.2.1 * p.1 * Complex.log (W p / p.1) = p.2.2)
    (hnear : ∀ p ∈ inverseActionRoom, ‖W p - p.2.2‖ ≤ ‖p.2.2‖ / 4) {q δ A₀ A₁ : ℂ} {τ : ℝ}
    (hroom : (q, δ, A₀ + (τ : ℂ) * (A₁ - A₀)) ∈ inverseActionRoom) :
    1 + δ * q / W (q, δ, A₀ + (τ : ℂ) * (A₁ - A₀)) ≠ 0 ∧
      HasDerivAt (fun s : ℝ => W (q, δ, A₀ + (s : ℂ) * (A₁ - A₀)))
        ((A₁ - A₀) / (1 + δ * q / W (q, δ, A₀ + (τ : ℂ) * (A₁ - A₀)))) τ := by
  let a : ℂ := A₀ + (τ : ℂ) * (A₁ - A₀)
  let v : ℂ := A₁ - A₀
  let p : ℂ × ℂ × ℂ := (q, δ, a)
  let w : ℂ := W p
  let y : ℂ := a / q
  let z : ℂ := w / q
  let line : ℂ → ℂ × ℂ × ℂ := fun t => (q, δ, A₀ + t * v)
  let curve : ℂ → ℂ := fun t => W (line t)
  have hroomPt : p ∈ inverseActionRoom := by
    simpa [p, a] using hroom
  have hparts := hroomPt
  change ‖δ‖ < 1 / 64 ∧ ‖q‖ / 2 < ‖a‖ ∧
    -(‖a‖ * ‖q‖ / 2) < (a * starRingEnd ℂ q).re at hparts
  rcases hparts with ⟨hδ, hA, hsector⟩
  have hApos : 0 < ‖a‖ := by
    have hnonneg : 0 ≤ ‖q‖ / 2 := by positivity
    exact lt_of_le_of_lt hnonneg hA
  have hq : q ≠ 0 := by
    intro h
    subst q
    have : 0 < 0 := by simpa using hsector
    exact (lt_irrefl 0) this
  have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have ha : a ≠ 0 := norm_pos_iff.mp hApos
  have hwclose : ‖w - a‖ ≤ ‖a‖ / 4 := by
    simpa [p, w] using hnear p (by simpa [p, a] using hroom)
  have hwlower : (3 / 4 : ℝ) * ‖a‖ ≤ ‖w‖ := by
    have htriangle : ‖a‖ ≤ ‖w - a‖ + ‖w‖ := by
      calc
        ‖a‖ = ‖(a - w) + w‖ := by congr 1 <;> ring
        _ ≤ ‖a - w‖ + ‖w‖ := norm_add_le _ _
        _ = ‖w - a‖ + ‖w‖ := by rw [show a - w = -(w - a) by ring, norm_neg]
    nlinarith [hwclose]
  have hw : w ≠ 0 := norm_pos_iff.mp (by nlinarith [hApos, hwlower])
  have hqstar : q * starRingEnd ℂ q = (‖q‖ ^ 2 : ℂ) := by
    simpa using Complex.mul_conj' q
  have hsectorRel : y.re * ‖q‖ ^ 2 = (a * starRingEnd ℂ q).re := by
    have hmul : y * (‖q‖ ^ 2 : ℂ) = a * starRingEnd ℂ q := by
      dsimp [y]
      rw [← hqstar]
      field_simp [hq] <;> ring
    have h := congrArg Complex.re hmul
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_pow, zero_mul,
      mul_zero, sub_zero] using h
  have hsectorScaled : -(‖a‖ * ‖q‖ / 2) < y.re * ‖q‖ ^ 2 := by
    simpa [hsectorRel] using hsector
  have hsectorBound : -(‖y‖ / 2) < y.re := by
    have hscale : (-(‖a‖ / ‖q‖ / 2)) * ‖q‖ ^ 2 = -(‖a‖ * ‖q‖ / 2) := by
      field_simp [hqnorm.ne'] <;> ring
    have hmul : (-(‖a‖ / ‖q‖ / 2)) * ‖q‖ ^ 2 < y.re * ‖q‖ ^ 2 := by
      rw [hscale]
      exact hsectorScaled
    have h := (mul_lt_mul_iff_of_pos_right (sq_pos_of_pos hqnorm)).mp hmul
    simpa [y, Complex.norm_div] using h
  have hdist : ‖z - y‖ ≤ ‖y‖ / 4 := by
    dsimp [z, y, w, p]
    calc
      ‖W (q, δ, a) / q - a / q‖ = ‖(W (q, δ, a) - a) / q‖ := by rw [← sub_div]
      _ = ‖W (q, δ, a) - a‖ / ‖q‖ := Complex.norm_div _ _
      _ ≤ (‖a‖ / 4) / ‖q‖ := div_le_div_of_nonneg_right hwclose (norm_nonneg _)
      _ = ‖a / q‖ / 4 := by rw [Complex.norm_div]; ring
  have hznorm : (3 / 4 : ℝ) * ‖y‖ ≤ ‖z‖ := by
    have htriangle : ‖y‖ ≤ ‖z‖ + ‖z - y‖ := by
      calc
        ‖y‖ = ‖(y - z) + z‖ := by congr 1 <;> ring
        _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
        _ = ‖z - y‖ + ‖z‖ := by rw [show y - z = -(z - y) by ring, norm_neg]
        _ = ‖z‖ + ‖z - y‖ := by ring
    nlinarith [hdist]
  have hslit : z ∈ Complex.slitPlane := by
    by_contra hn
    rw [Complex.mem_slitPlane_iff] at hn
    push_neg at hn
    rcases hn with ⟨hzre, hzim⟩
    have hzreal : z = (z.re : ℂ) := by
      apply Complex.ext_iff.mpr
      constructor <;> simp [hzim]
    have hznormeq : ‖z‖ = -z.re := by
      calc
        ‖z‖ = ‖(z.re : ℂ)‖ := congrArg norm hzreal
        _ = |z.re| := by simp [Real.norm_eq_abs]
        _ = -z.re := abs_of_nonpos hzre
    have hyre : y.re = z.re + (y - z).re := by
      have h := congrArg Complex.re (show y = z + (y - z) by ring)
      simpa [Complex.add_re, Complex.sub_re] using h
    have hupper : y.re ≤ -(‖y‖ / 2) := by
      calc
        y.re = z.re + (y - z).re := hyre
        _ ≤ z.re + ‖y - z‖ := by linarith [Complex.re_le_norm (y - z)]
        _ = -‖z‖ + ‖z - y‖ := by
          rw [show y - z = -(z - y) by ring, norm_neg]
          rw [hznormeq]
          ring
        _ ≤ -(3 / 4 : ℝ) * ‖y‖ + ‖y‖ / 4 := by nlinarith [hznorm, hdist]
        _ = -(‖y‖ / 2) := by ring
    exact (not_lt_of_ge hupper) hsectorBound
  have hwpos : 0 < ‖w‖ := by nlinarith [hApos, hwlower]
  have hratio : ‖q‖ / ‖w‖ < 8 / 3 := by
    rw [div_lt_iff₀ hwpos]
    nlinarith [hA, hwlower]
  have hratioPos : 0 < ‖q‖ / ‖w‖ := div_pos hqnorm hwpos
  have hcorrection : ‖δ * q / w‖ < 1 := by
    rw [Complex.norm_div, Complex.norm_mul]
    calc
      ‖δ‖ * ‖q‖ / ‖w‖ = ‖δ‖ * (‖q‖ / ‖w‖) := by ring
      _ < (1 / 64 : ℝ) * (8 / 3) := by
        exact (mul_lt_mul_of_pos_right hδ hratioPos).trans
          (mul_lt_mul_of_pos_left hratio (by norm_num))
      _ < 1 := by norm_num
  have hden : 1 + δ * q / w ≠ 0 := by
    intro h
    have hc : δ * q / w = -1 := by linear_combination h
    rw [hc, norm_neg] at hcorrection
    norm_num at hcorrection
  have hline : AnalyticAt ℂ line (τ : ℂ) := by
    change AnalyticAt ℂ (fun t : ℂ => (q, δ, A₀ + t * v)) (τ : ℂ)
    exact analyticAt_const.prod (analyticAt_const.prod
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const)))
  have hroomOpen : IsOpen inverseActionRoom := by
    unfold inverseActionRoom
    have hset : {p : ℂ × ℂ × ℂ | ‖p.2.1‖ < 1 / 64 ∧
        ‖p.1‖ / 2 < ‖p.2.2‖ ∧
        -(‖p.2.2‖ * ‖p.1‖ / 2) < (p.2.2 * starRingEnd ℂ p.1).re} =
        {p | ‖p.2.1‖ < 1 / 64} ∩ {p | ‖p.1‖ / 2 < ‖p.2.2‖} ∩
          {p | -(‖p.2.2‖ * ‖p.1‖ / 2) < (p.2.2 * starRingEnd ℂ p.1).re} := by
      ext p
      simp [and_assoc]
    rw [hset]
    apply IsOpen.inter
    · apply IsOpen.inter
      · apply isOpen_lt <;> fun_prop
      · apply isOpen_lt <;> fun_prop
    · apply isOpen_lt <;> fun_prop
  have hWline : AnalyticAt ℂ W (line (τ : ℂ)) := by
    simpa [line, p, a, v] using hW p hroomPt
  have hcurveAn : AnalyticAt ℂ curve (τ : ℂ) := by
    exact hWline.comp hline
  have hcurve : HasDerivAt curve (deriv curve (τ : ℂ)) (τ : ℂ) :=
    hcurveAn.differentiableAt.hasDerivAt
  have hcurveValue : curve (τ : ℂ) = w := by
    simp [curve, line, p, a, v, w]
  have hslitCurve : curve (τ : ℂ) / q ∈ Complex.slitPlane := by
    simpa [hcurveValue, z] using hslit
  have harg : HasDerivAt (fun t : ℂ => curve t / q)
      (deriv curve (τ : ℂ) / q) (τ : ℂ) := by
    simpa using hcurve.div_const q
  have hlog : HasDerivAt (fun t : ℂ => Complex.log (curve t / q))
      ((deriv curve (τ : ℂ) / q) / (curve (τ : ℂ) / q)) (τ : ℂ) := by
    have hlog' := (Complex.hasDerivAt_log hslitCurve).comp (τ : ℂ) harg
    convert hlog' using 1
    · rfl
    · rw [hcurveValue]
      field_simp [hq, hw] <;> ring
  have hlineMem : line (τ : ℂ) ∈ inverseActionRoom := by
    simpa [line, p, a, v] using hroomPt
  have hnearLine : ∀ᶠ t : ℂ in 𝓝 (τ : ℂ), line t ∈ inverseActionRoom :=
    hline.continuousAt.eventually_mem (hroomOpen.mem_nhds hlineMem)
  have hidentity :
      (fun t : ℂ => curve t + δ * q * Complex.log (curve t / q)) =ᶠ[𝓝 (τ : ℂ)]
        (fun t : ℂ => A₀ + t * v) := by
    filter_upwards [hnearLine] with t ht
    simpa [curve, line, v] using heq (line t) ht
  have hleft := hcurve.add (hlog.const_mul (δ * q))
  have hright := (hasDerivAt_const (τ : ℂ) A₀).add
    ((hasDerivAt_id (τ : ℂ)).mul_const v)
  have hderiv : deriv curve (τ : ℂ) + (δ * q) *
      ((deriv curve (τ : ℂ) / q) / (curve (τ : ℂ) / q)) = v := by
    have h := (hleft.congr_of_eventuallyEq hidentity.symm).unique hright
    simpa using h
  have hfrac : ((deriv curve (τ : ℂ) / q) / (curve (τ : ℂ) / q)) =
      deriv curve (τ : ℂ) / w := by
    rw [hcurveValue]
    field_simp [hq, hw]
  rw [hfrac] at hderiv
  have hfactor : (1 + δ * q / w) * deriv curve (τ : ℂ) =
      deriv curve (τ : ℂ) + (δ * q) * (deriv curve (τ : ℂ) / w) := by
    field_simp [hw] <;> ring
  have hsolve : (1 + δ * q / w) * deriv curve (τ : ℂ) = v := by
    rw [hfactor]
    exact hderiv
  have htarget : deriv curve (τ : ℂ) = v / (1 + δ * q / w) := by
    apply (eq_div_iff hden).2
    simpa [mul_comm] using hsolve
  have hreal : HasDerivAt (fun s : ℝ => W (q, δ, A₀ + (s : ℂ) * v))
      (deriv curve (τ : ℂ)) τ := by
    simpa [curve, line, v] using hcurve.comp_ofReal
  refine ⟨?_, ?_⟩
  · simpa [p, a, w] using hden
  · rw [← htarget]
    simpa [p, a, v, w] using hreal

end Hilbert16.AdditiveA
