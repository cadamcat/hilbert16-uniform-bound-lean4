import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartDomain
import Hilbert16.OneRateLayers.PathSupply.Context
/-! # The horizontal phase of a chart determination, with explicit constants -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- Iterates of the triangular logarithm recursion are complex analytic at every point of the chart
domain: free entries are analytic because the free logarithms are, and dependent entries are sums
of coefficients times exponentials plus the chart background, which is analytic where the ordinary
function lies in the background's domain. -/
private theorem chartHorizontalIterate_analyticAt (E : FlagChartExtension C) (P : FreePath F)
    {f : ℂ → ComplexSpace n} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (d : ℕ) (i : Fin m) {z : ℂ} (hz : z ∈ chartDomain E P f U) :
    AnalyticAt ℂ
      (fun w => (flagLogStep F (E.background (f w)) (P.freeLog w))^[d] 0 i) z := by
  induction d generalizing i z with
  | zero =>
      simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z)
  | succ d ih =>
      have hiterate :
          (fun w => (flagLogStep F (E.background (f w)) (P.freeLog w))^[d + 1] 0 i) =
            fun w => flagLogStep F (E.background (f w)) (P.freeLog w)
              ((flagLogStep F (E.background (f w)) (P.freeLog w))^[d] 0) i := by
        funext w
        simp only [Function.iterate_succ_apply']
      rw [hiterate]
      by_cases hfree : i ∈ Set.range F.freeNode
      · have hlam :
            AnalyticAt ℂ (fun w => P.freeLog w (Classical.choose hfree)) z :=
          (analyticAt_pi_iff.mp (P.freeLog_analytic z hz.1)) (Classical.choose hfree)
        simpa [flagLogStep, hfree] using hlam
      · have hprev (j : Fin m) :
            AnalyticAt ℂ
              (fun w => (flagLogStep F (E.background (f w)) (P.freeLog w))^[d] 0 j) z :=
          ih j hz
        have hsum : AnalyticAt ℂ
            (∑ j : Fin m, fun w => (F.coefficient i j : ℂ) *
              Complex.exp (((flagLogStep F (E.background (f w)) (P.freeLog w))^[d] 0) j)) z := by
          apply Finset.univ.analyticAt_sum
          intro j hj
          exact analyticAt_const.mul (analyticAt_cexp.comp (hprev j))
        have hsum' : AnalyticAt ℂ
            (fun w => ∑ j, (F.coefficient i j : ℂ) *
              Complex.exp (((flagLogStep F (E.background (f w)) (P.freeLog w))^[d] 0) j)) z := by
          have hsum_eq :
              (∑ j : Fin m, fun w => (F.coefficient i j : ℂ) *
                Complex.exp (((flagLogStep F (E.background (f w)) (P.freeLog w))^[d] 0) j)) =
                (fun w => ∑ j, (F.coefficient i j : ℂ) *
                  Complex.exp (((flagLogStep F (E.background (f w)) (P.freeLog w))^[d] 0) j)) := by
            funext w
            exact Fintype.sum_apply w _
          rw [← hsum_eq]
          exact hsum
        have hbackground : AnalyticAt ℂ (fun w => E.background (f w) i) z :=
          (E.background_analytic i (f z) hz.2.2).comp (hf z hz.2.1)
        have hdependent : AnalyticAt ℂ
            (fun w => ∑ j, (F.coefficient i j : ℂ) *
              Complex.exp (((flagLogStep F (E.background (f w)) (P.freeLog w))^[d] 0) j) +
                E.background (f w) i) z :=
          hsum'.add hbackground
        simpa [flagLogStep, hfree] using hdependent

/-- The logarithm of one band of a chart determination is complex analytic on the chart domain. -/
private theorem chartHorizontalLog_analyticAt (E : FlagChartExtension C) (P : FreePath F)
    {f : ℂ → ComplexSpace n} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (j : Fin m) {z : ℂ}
    (hz : z ∈ chartDomain E P f U) :
    AnalyticAt ℂ (fun w => flagLogVector F (E.background (f w)) (P.freeLog w) j) z :=
  chartHorizontalIterate_analyticAt E P hf m j hz

/-- Cauchy–Riemann equations at a point of complex differentiability: the real derivative of the
imaginary part in the real direction is the imaginary part of the complex derivative, and the real
derivative of the real part in the imaginary direction is its negative. -/
private theorem chartHorizontal_cauchyRiemann {L : ℂ → ℂ} {z : ℂ} (hL : AnalyticAt ℂ L z) :
    fderiv ℝ (fun w => (L w).im) z 1 = (deriv L z).im ∧
      fderiv ℝ (fun w => (L w).re) z Complex.I = -(deriv L z).im := by
  have hd : HasDerivAt L (deriv L z) z := hL.differentiableAt.hasDerivAt
  have hFr := hd.hasFDerivAt.restrictScalars ℝ
  have hfunIm : (Complex.imCLM ∘ L) = fun w => (L w).im := by
    funext w
    simp [Complex.imCLM_apply]
  have hfunRe : (Complex.reCLM ∘ L) = fun w => (L w).re := by
    funext w
    simp [Complex.reCLM_apply]
  have him := Complex.imCLM.hasFDerivAt.comp z hFr
  have hre := Complex.reCLM.hasFDerivAt.comp z hFr
  rw [hfunIm] at him
  rw [hfunRe] at hre
  constructor
  · rw [him.fderiv]
    simp
  · rw [hre.fderiv]
    simp

/-- A polylogarithmic rate is at most exponential in its argument, with an explicit coefficient. -/
private theorem chartHorizontal_rate_le_exponential {A x : ℝ} {n : ℕ}
    (hA : 0 < A) (hx : 1 < x) :
    A * x * (1 + Real.log x) ^ n ≤
      Real.exp ((A * (2 : ℝ) ^ n + (n : ℝ) + 1) * x) := by
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx.le
  have hlog : Real.log x ≤ x := by
    exact (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hbase0 : 0 ≤ 1 + Real.log x := by linarith
  have hbase : 1 + Real.log x ≤ 2 * x := by linarith
  have hxexp : x ≤ Real.exp x := by
    have h := Real.add_one_le_exp x
    linarith
  have hpowexp : x ^ (n + 1) ≤ Real.exp (((n : ℝ) + 1) * x) := by
    calc
      x ^ (n + 1) ≤ Real.exp x ^ (n + 1) :=
        pow_le_pow_left₀ hx0.le hxexp _
      _ = Real.exp (((n : ℝ) + 1) * x) := by
        simpa [Nat.cast_add, Nat.cast_one, mul_comm] using
          (Real.exp_nat_mul x (n + 1)).symm
  have hpoly : x ^ (n + 1) ≤ Real.exp (((n : ℝ) + 1) * x) := hpowexp
  have hcoef : A * (2 : ℝ) ^ n ≤ Real.exp (A * (2 : ℝ) ^ n) := by
    have hk := Real.add_one_le_exp (A * (2 : ℝ) ^ n)
    linarith
  have hcoefx : A * (2 : ℝ) ^ n ≤ A * (2 : ℝ) ^ n * x := by
    have hK : 0 ≤ A * (2 : ℝ) ^ n := by positivity
    nlinarith
  calc
    A * x * (1 + Real.log x) ^ n ≤ A * x * (2 * x) ^ n := by
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_left₀ hbase0 hbase _
      · positivity
    _ = A * (2 : ℝ) ^ n * x ^ (n + 1) := by
      rw [mul_pow, pow_succ]
      ring
    _ ≤ Real.exp (A * (2 : ℝ) ^ n) *
          Real.exp (((n : ℝ) + 1) * x) := by
      exact mul_le_mul hcoef hpoly (by positivity) (by positivity)
    _ = Real.exp (A * (2 : ℝ) ^ n + ((n : ℝ) + 1) * x) := by
      rw [← Real.exp_add]
    _ ≤ Real.exp ((A * (2 : ℝ) ^ n + (n : ℝ) + 1) * x) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hcoefx]

/-- On the angular range of path estimates of a chart determination, wherever the estimate error
is at most one, the horizontal derivative of the own band phase is at most `exp (c f_j)` with
`c = C 2^p + p + 1`, for any `C` and `p` bounding the estimate constant and polylog power: the chart
logarithms are holomorphic, so `∂_u Im L_j = −∂_v Re L_j`, which is at most `error · Λ_j ≤ Λ_j`.

Proof sketch. The logarithm `w ↦ flagLogVector F (E.background (f w)) (P.freeLog w) j` is complex
analytic at every point of `chartDomain E P f U` (as in `chartLogIterate_analyticAt`,
PathSupply/Pending/ChartLogSmooth.lean:20–60, with `d = m`), and `z` lies there
(`H.determination_domain true j hz`). For a complex-differentiable `L` at `z`,
`fderiv ℝ L z v = v * deriv L z` (`HasDerivAt.hasFDerivAt.restrictScalars ℝ`), so
`fderiv ℝ (Im ∘ L) z 1 = (deriv L z).im` and `fderiv ℝ (Re ∘ L) z I = (I * deriv L z).re =
-(deriv L z).im` (`Complex.imCLM`, `Complex.reCLM` composed with the `fderiv`). Hence the left side
equals `|fderiv ℝ (fun w => (L w).re) z I| ≤ H.error.value z.re * P.rate j z.re`
(`H.vertical_real_speed true j j z le_rfl hz`) `≤ P.rate j z.re` (`he`, `rate > 0` by
`H.positive`, using `start < z.re` from `hz`) `≤ H.constant f (1 + log f)^H.polylogPower`
(`H.first_bounds`) `≤ C f (1 + log f)^p` (`1 < f` by `H.positive`) `≤ exp ((C 2^p + p + 1) f)`
(as in `polylog_rate_le_exponential`, Blueprint/Pending/PathHorizontalOfDefect.lean:12). -/
theorem chartDetermination_horizontal_phase_le (E : FlagChartExtension C) (P : FreePath F)
    {f : ℂ → ComplexSpace n} {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    {N : ℕ} {width start : ℝ}
    (H : PathEstimates P (fun _ _ => chartDetermination E P f U hU hf) N width start)
    {Cc : ℝ} {p : ℕ} (hC : H.constant ≤ Cc) (hp : H.polylogPower ≤ p)
    (j : Fin m) (z : ℂ) (hz : z ∈ angularRange P j width start) (he : H.error.value z.re ≤ 1) :
    |fderiv ℝ (fun w => ((chartDetermination E P f U hU hf).logarithm j w).im) z 1| ≤
      Real.exp ((Cc * 2 ^ p + p + 1) * P.referenceLog j z.re) := by
  have hz0 : z ∈ chartDomain E P f U := H.determination_domain true j hz
  obtain ⟨hIm, hRe⟩ := chartHorizontal_cauchyRiemann
    (chartHorizontalLog_analyticAt E P hf j hz0)
  have hspeed : |fderiv ℝ (fun w => (flagLogVector F (E.background (f w)) (P.freeLog w) j).re)
      z Complex.I| ≤ H.error.value z.re * P.rate j z.re :=
    H.vertical_real_speed true j j z le_rfl hz
  have habs : |fderiv ℝ (fun w => (flagLogVector F (E.background (f w)) (P.freeLog w) j).im)
      z 1| = |fderiv ℝ (fun w => (flagLogVector F (E.background (f w)) (P.freeLog w) j).re)
      z Complex.I| := by
    rw [hIm, hRe, abs_neg]
  have hpos := H.positive j z.re hz.1
  have hx : 1 < P.referenceLog j z.re := hpos.1
  have hrate0 : 0 < P.rate j z.re := hpos.2
  have hbound : P.rate j z.re ≤ H.constant * P.referenceLog j z.re *
      (1 + Real.log (P.referenceLog j z.re)) ^ H.polylogPower :=
    (H.first_bounds j z.re hz.1).2
  have hCpos : 0 < Cc := lt_of_lt_of_le H.constant_positive hC
  have hx0 : 0 ≤ P.referenceLog j z.re := by linarith
  have hlog0 : 0 ≤ Real.log (P.referenceLog j z.re) := Real.log_nonneg hx.le
  have hbase : (1 : ℝ) ≤ 1 + Real.log (P.referenceLog j z.re) := by linarith
  have hB0 : 0 ≤ (1 + Real.log (P.referenceLog j z.re)) ^ H.polylogPower :=
    pow_nonneg (by linarith) _
  have hBp : (1 + Real.log (P.referenceLog j z.re)) ^ H.polylogPower ≤
      (1 + Real.log (P.referenceLog j z.re)) ^ p := pow_le_pow_right₀ hbase hp
  have hrate_le : P.rate j z.re ≤
      Cc * P.referenceLog j z.re * (1 + Real.log (P.referenceLog j z.re)) ^ p := by
    calc P.rate j z.re
        ≤ H.constant * P.referenceLog j z.re *
            (1 + Real.log (P.referenceLog j z.re)) ^ H.polylogPower := hbound
      _ ≤ Cc * P.referenceLog j z.re *
            (1 + Real.log (P.referenceLog j z.re)) ^ H.polylogPower :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hx0) hB0
      _ ≤ Cc * P.referenceLog j z.re * (1 + Real.log (P.referenceLog j z.re)) ^ p :=
          mul_le_mul_of_nonneg_left hBp (mul_nonneg hCpos.le hx0)
  have hexp : Cc * P.referenceLog j z.re * (1 + Real.log (P.referenceLog j z.re)) ^ p ≤
      Real.exp ((Cc * 2 ^ p + p + 1) * P.referenceLog j z.re) :=
    chartHorizontal_rate_le_exponential hCpos hx
  have hmain : |fderiv ℝ (fun w => (flagLogVector F (E.background (f w)) (P.freeLog w) j).im)
      z 1| ≤ Real.exp ((Cc * 2 ^ p + p + 1) * P.referenceLog j z.re) := by
    rw [habs]
    exact le_trans hspeed
      (le_trans (mul_le_of_le_one_left hrate0.le he) (le_trans hrate_le hexp))
  exact hmain

end Hilbert16.OneRateLayers.PathSupply
