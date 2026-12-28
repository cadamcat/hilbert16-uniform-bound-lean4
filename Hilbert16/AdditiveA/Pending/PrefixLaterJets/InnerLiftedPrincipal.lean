import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LiftedArgs
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ThetaInnerPoint
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The lifted logarithm of a primary inner clock is its principal logarithm -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- For `0 ≤ b ≤ π/2` with `sin b ≤ 3/29`, we have `b ≤ 6/29`, by Jordan's inequality `2 b / π ≤ sin b`. -/
private theorem le_six_div_twentynine_of_sin_le (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ Real.pi / 2)
    (hs : Real.sin b ≤ 3 / 29) : b ≤ 6 / 29 := by
  have hj := Real.mul_le_sin hb0 hb1
  have hpi4 := Real.pi_le_four
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have key : b = (Real.pi / 2) * (2 / Real.pi * b) := by field_simp
  have h2 : (Real.pi / 2) * (2 / Real.pi * b) ≤ 2 * (3 / 29) :=
    mul_le_mul (by linarith) (hj.trans hs) (mul_nonneg (by positivity) hb0) (by norm_num)
  linarith

/-- For `‖w‖ ≤ 3/32`, the argument of `1 + w` has absolute value at most `6/29`. -/
private theorem abs_arg_one_add_le (w : ℂ) (hw : ‖w‖ ≤ 3 / 32) :
    |(1 + w).arg| ≤ 6 / 29 := by
  have hre_w : |w.re| ≤ 3 / 32 := (Complex.abs_re_le_norm w).trans hw
  have hwlo := (abs_le.mp hre_w).1
  have hnorm : 29 / 32 ≤ ‖1 + w‖ := by
    have h1 := Complex.re_le_norm (1 + w)
    rw [Complex.add_re, Complex.one_re] at h1
    linarith
  have him : |(1 + w).im| ≤ 3 / 32 := by
    rw [Complex.add_im, Complex.one_im, zero_add]
    exact (Complex.abs_im_le_norm w).trans hw
  have hsin : |Real.sin (1 + w).arg| ≤ 3 / 29 := by
    rw [Complex.sin_arg, abs_div, abs_norm,
      div_le_iff₀ (show (0 : ℝ) < ‖1 + w‖ by linarith)]
    linarith
  have hre : 0 ≤ (1 + w).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hab : |(1 + w).arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hre
  have hs := abs_le.mp hsin
  rcases le_total 0 (1 + w).arg with h0 | h0
  · rw [abs_of_nonneg h0]
    exact le_six_div_twentynine_of_sin_le _ h0 (abs_le.mp hab).2 hs.2
  · rw [abs_of_nonpos h0]
    have h := le_six_div_twentynine_of_sin_le (-(1 + w).arg) (by linarith)
      (by linarith [(abs_le.mp hab).1]) (by rw [Real.sin_neg]; linarith [hs.1])
    linarith

/-- The number `π` exceeds `14/5`: `cos (7/5) ≥ 1/50 > 0`, while `cos` is nonpositive on `[π/2, 3π/2]`. -/
private theorem fourteen_fifths_lt_pi : (14 / 5 : ℝ) < Real.pi := by
  by_contra hlt
  have hle : Real.pi ≤ 14 / 5 := not_lt.mp hlt
  have hcos := Real.one_sub_sq_div_two_le_cos (x := 7 / 5)
  have hnp := Real.cos_nonpos_of_pi_div_two_le_of_le (x := 7 / 5)
    (by linarith) (by linarith [Real.two_le_pi])
  norm_num at hcos
  linarith

/-- For a primary inner clock, where the logarithm of the leading scale has imaginary part at most `5/2` and the inner unit
perturbation at the geometric point is small, the lifted logarithm of the inner clock is its principal logarithm.

Proof sketch: `Complex.exp (innerLiftedLog …) = chartClock0Val G x`: `innerLiftedLog = innerLeadLog + log (1 + Θ_q)`
(`LiftedArgs.lean`), `exp (log (1 + Θ_q)) = 1 + Θ_q` (`1 + Θ_q ≠ 0`) and `1 + Θ_q(geom) = chartClock0Val G x · exp (−innerLeadLog)`
(`one_add_additiveThetaInner_geomPoint`, `ThetaInnerPoint.lean`). Its imaginary part is
`Im (nodeScaleLog l) + Im (log (1 + Θ_q))` (`innerLeadLog = log A₁ + nodeScaleLog l` with real `log A₁`), at most `5/2 + 1/8 < π` in
absolute value (`|arg (1 + Θ)| ≤ arcsin ‖Θ‖`, or `|Im log (1 + Θ)| ≤ ‖log (1 + Θ)‖ ≤ 2 ‖Θ‖` for `‖Θ‖ ≤ 1/2`), so
`Complex.log_exp` (`-π < Im ∧ Im ≤ π`) gives `Complex.log (chartClock0Val G x) = innerLiftedLog …`.
Source: `06-additive.tex:1316–1320`. -/
theorem innerLiftedLog_eq_log (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) (x : ComplexSpace (n + k))
    (hIm : |(nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x).im| ≤ 5 / 2)
    (hθ : ‖additiveThetaInner G (additiveGeomPoint hmodel X G x)‖ ≤ 3 / 32) :
    innerLiftedLog hmodel X G r0 x = Complex.log (chartClock0Val G x) := by
  -- the inner unit perturbation has norm at most `3/32 < 1`, so `1 + Θ ≠ 0`
  have hne : (1 + additiveThetaInner G (additiveGeomPoint hmodel X G x)) ≠ 0 := by
    intro h
    have h1 : additiveThetaInner G (additiveGeomPoint hmodel X G x) = -1 := by
      linear_combination h
    rw [h1, norm_neg, norm_one] at hθ
    norm_num at hθ
  -- the imaginary part of `log (1 + Θ)` is the argument of `1 + Θ`, of absolute value at most `6/29`
  have hImlog : |(Complex.log (1 + additiveThetaInner G (additiveGeomPoint hmodel X G x))).im| ≤
      6 / 29 := by
    rw [Complex.log_im]
    exact abs_arg_one_add_le _ hθ
  -- the leading part of the lifted logarithm has the imaginary part of the node scale
  have hImL : (innerLeadLog G r0 x).im =
      (nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x).im := by
    simp [innerLeadLog]
  have hIml : |(innerLiftedLog hmodel X G r0 x).im| ≤ 5 / 2 + 6 / 29 := by
    unfold innerLiftedLog
    rw [Complex.add_im, hImL]
    have htri := abs_add_le
      (nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x).im
      (Complex.log (1 + additiveThetaInner G (additiveGeomPoint hmodel X G x))).im
    linarith
  -- the lifted logarithm exponentiates to the inner clock
  have hexp : Complex.exp (innerLiftedLog hmodel X G r0 x) = chartClock0Val G x := by
    have hL : Complex.exp (innerLeadLog G r0 x) * Complex.exp (-innerLeadLog G r0 x) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    unfold innerLiftedLog
    rw [Complex.exp_add, Complex.exp_log hne,
      one_add_additiveThetaInner_geomPoint hmodel X G x hc]
    linear_combination (chartClock0Val G x) * hL
  -- its imaginary part lies in `(-π, π]`, so the principal logarithm recovers it
  have hpi : (14 / 5 : ℝ) < Real.pi := fourteen_fifths_lt_pi
  obtain ⟨hlo, hhi⟩ := abs_le.mp hIml
  have h1 : -Real.pi < (innerLiftedLog hmodel X G r0 x).im := by linarith
  have h2 : (innerLiftedLog hmodel X G r0 x).im ≤ Real.pi := by linarith
  rw [← hexp]
  exact (Complex.log_exp h1 h2).symm

end Hilbert16.AdditiveA
