import Mathlib.Analysis.Complex.TaylorSeries
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.AgreeStateMul
import Hilbert16.MixedLayers.Pending.ChargeSetsLower
import Hilbert16.MixedLayers.Pending.FastInputCoeffEquation
import Hilbert16.MixedLayers.Pending.FastInputLogAnalytic
import Hilbert16.MixedLayers.Pending.FastInputSeries
import Hilbert16.MixedLayers.Pending.FieldRowVanish
import Hilbert16.MixedLayers.Pending.FieldStateAnalytic
import Hilbert16.MixedLayers.Pending.InputStateTaylor
import Hilbert16.MixedLayers.Pending.ProductAnalytic
import Hilbert16.MixedLayers.Pending.TaylorDeriv
import Hilbert16.MixedLayers.Pending.TaylorInputLhs
import Hilbert16.MixedLayers.Pending.TaylorInputRhs
import Hilbert16.MixedLayers.Pending.TaylorProduct
/-!
# The analytic input equation

Below the input cutoff the input logarithm is a convergent power series in the
state, and the input equation holds as an identity of analytic functions of the
state: both sides are analytic on the state disc and their Taylor coefficients
at zero agree by the coefficient form of the equation.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Two functions holomorphic on a disc about zero with the same derivatives at
zero agree on the disc. -/
theorem eqOn_ball_of_iteratedDeriv_eq {f g : ℂ → ℂ} {ρ : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 ρ)) (hg : DifferentiableOn ℂ g (Metric.ball 0 ρ))
    (h : ∀ j, iteratedDeriv j f 0 = iteratedDeriv j g 0) {z : ℂ} (hz : z ∈ Metric.ball 0 ρ) :
    f z = g z := by
  rw [← Complex.taylorSeries_eq_on_ball hf hz, ← Complex.taylorSeries_eq_on_ball hg hz]
  simp_rw [h]

theorem cf_coeff_taylorSeries {n : ℕ} (F : (Fin n → ℕ) → ℂ → ℂ) (j : ℕ) (κ : Fin n → ℕ) :
    cf (PowerSeries.coeff j (taylorSeries F)) κ = iteratedDeriv j (F κ) 0 / (j.factorial : ℂ) := by
  simp [taylorSeries, cf_ser]

/-- The truncated input logarithm is analytic in the state on the doubled state disc. -/
theorem rightTruncState_inputLog_analytic (S : MixedSpec) (h : S.damped = true)
    (R : FastChartRoom S) {N : ℕ} (x : MixedChartParameter S)
    (hx : x ∈ fastBaseDomain S N (4 * R.parameterRadius)) (κ : MixedFastIndex S) :
    AnalyticOnNhd ℂ (fun z => rightTruncState S N (fastInputLog S) κ (x, z))
      (Metric.ball 0 (8 * R.stateRadius)) := by
  intro z hz
  by_cases hB : mixedChartRightCharge S κ < N
  · simp only [rightTruncState, hB, if_true]
    have hz' : ‖z‖ < 8 * R.stateRadius := by simpa using hz
    exact (fastInputLog_analytic S h R κ hB (x, z) ⟨hx, hz'⟩).comp
      (AnalyticAt.prod analyticAt_const analyticAt_id)
  · simp only [rightTruncState, hB, if_false]
    exact analyticAt_const

/-- The input logarithm solves `(Δ - c v ∂_v) H = β - g_v - g ∂_v H` as an
analytic function of the state, below the input cutoff.
Source: `08-mixed.tex:830–846`. -/
theorem fastInputLog_equation (S : MixedSpec) (h : S.damped = true) (R : FastChartRoom S)
    {N : ℕ} (μ : MixedFastIndex S) (x : MixedChartParameter S)
    (hx : x ∈ fastBaseDomain S N (4 * R.parameterRadius)) {v : ℂ}
    (hv : ‖v‖ < 4 * R.stateRadius) (hB : mixedChartRightCharge S μ < N) :
    (mixedChartImbalance S μ : ℂ) * rightTruncState S N (fastInputLog S) μ (x, v) -
        x.1 * v * deriv (fun z => rightTruncState S N (fastInputLog S) μ (x, z)) v =
      leftTrunc S N (fastBeta S) μ x - deriv (mixedChartField S x.2.2 μ) v -
        mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν v)
          (fun ν => deriv (fun z => rightTruncState S N (fastInputLog S) ν (x, z)) v) μ := by
  have hr := R.state_positive
  have hrS := R.state_inside
  set H : MixedFastIndex S → ℂ → ℂ := fun κ z => rightTruncState S N (fastInputLog S) κ (x, z)
    with hH
  set F : MixedFastIndex S → ℂ → ℂ := fun κ z => mixedChartField S x.2.2 κ z with hF
  have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius := by
    have := hx.2.2.2
    have := R.parameter_positive
    have := R.parameter_inside
    linarith
  have hHan : ∀ κ, AnalyticOnNhd ℂ (H κ) (Metric.ball 0 (8 * R.stateRadius)) :=
    rightTruncState_inputLog_analytic S h R x hx
  have hFan : ∀ κ, AnalyticOnNhd ℂ (F κ) (Metric.ball 0 S.stateRadius) :=
    fun κ => mixedChartField_state_analytic S h hη κ
  have hb8 : Metric.ball (0 : ℂ) (4 * R.stateRadius) ⊆ Metric.ball 0 (8 * R.stateRadius) :=
    Metric.ball_subset_ball (by linarith)
  have hbS : Metric.ball (0 : ℂ) (4 * R.stateRadius) ⊆ Metric.ball 0 S.stateRadius :=
    Metric.ball_subset_ball (by linarith)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (4 * R.stateRadius) :=
    Metric.mem_ball_self (by linarith)
  have hH0 : ∀ κ, AnalyticAt ℂ (H κ) 0 := fun κ => hHan κ 0 (hb8 h0)
  have hF0 : ∀ κ, AnalyticAt ℂ (F κ) 0 := fun κ => hFan κ 0 (hbS h0)
  have hH'0 : ∀ κ, AnalyticAt ℂ (fun z => deriv (H κ) z) 0 :=
    fun κ => (hHan κ).deriv 0 (hb8 h0)
  -- the two sides as functions of the state
  set P : ℂ → ℂ := fun z =>
    mixedCoefficientProduct (fun ν => F ν z) (fun ν => deriv (H ν) z) μ with hP
  have hPan : AnalyticOnNhd ℂ P (Metric.ball 0 (4 * R.stateRadius)) :=
    analyticOnNhd_mixedCoefficientProduct (fun ν _ => (hFan ν).mono hbS)
      (fun ν _ => ((hHan ν).deriv).mono hb8)
  have hLd : DifferentiableOn ℂ
      (fun z => (mixedChartImbalance S μ : ℂ) * H μ z - x.1 * z * deriv (H μ) z)
      (Metric.ball 0 (4 * R.stateRadius)) := by
    have h1 := ((hHan μ).mono hb8).differentiableOn
    have h2 := (((hHan μ).deriv).mono hb8).differentiableOn
    fun_prop
  have hRd : DifferentiableOn ℂ
      (fun z => leftTrunc S N (fastBeta S) μ x - deriv (F μ) z - P z)
      (Metric.ball 0 (4 * R.stateRadius)) := by
    have h1 := (((hFan μ).deriv).mono hbS).differentiableOn
    have h2 := hPan.differentiableOn
    fun_prop
  -- Taylor coefficients
  have hTF : ∀ k κ, cf (PowerSeries.coeff k (taylorSeries F)) κ =
      cf (PowerSeries.coeff k (fieldSer S x.2.2)) κ := by
    intro k κ
    rw [fieldSer, cf_coeff_taylorSeries, cf_coeff_taylorSeries]
    by_cases hκ : κ = 0
    · subst hκ
      simp only [hF, fastField, if_true]
      rw [mixedChartField_zero_row S h hη k]
      simp
    · simp [hF, fastField, hκ]
  have hTH : ∀ k, AgreeOn (rightSet S N) (PowerSeries.coeff k (taylorSeries H))
      (PowerSeries.coeff k (inputSer S x)) := by
    intro k κ hκ
    rw [cf_coeff_taylorSeries, hH, rightTruncState_inputLog_taylor S R x hx κ k,
      if_pos (show mixedChartRightCharge S κ < N from hκ)]
    simp [inputSer, cf_ser]
  have hprod : ∀ j, iteratedDeriv j P 0 / (j.factorial : ℂ) =
      cf (PowerSeries.coeff j (fieldSer S x.2.2 * PowerSeries.derivative (inputSer S x))) μ := by
    intro j
    have e1 := taylorSeries_product (A := F) (B := fun κ z => deriv (H κ) z) hF0 hH'0
    rw [taylorSeries_deriv] at e1
    have e2 := congrArg (fun s => cf (PowerSeries.coeff j s) μ) e1
    simp only [cf_coeff_taylorSeries] at e2
    rw [hP, e2]
    exact AgreeOn.coeff_mul_derivative (chargeSets_isLowerSet S h N).2
      (fun k κ _ => hTF k κ) hTH j μ hB
  have hβ : leftTrunc S N (fastBeta S) μ x = cf (betaSer S x) μ := by
    rw [betaSer, cf_ser, leftTrunc]
    by_cases hA : mixedChartLeftCharge S μ < N
    · rw [if_pos hA]
    · rw [if_neg hA, fastBeta, if_neg]
      rintro ⟨-, hbal⟩
      apply hA
      have : mixedChartRightCharge S μ = mixedChartLeftCharge S μ := by
        unfold mixedChartImbalance at hbal
        linarith
      rw [← this]
      exact hB
  have key : ∀ j,
      iteratedDeriv j (fun z => (mixedChartImbalance S μ : ℂ) * H μ z - x.1 * z * deriv (H μ) z) 0 =
        iteratedDeriv j (fun z => leftTrunc S N (fastBeta S) μ x - deriv (F μ) z - P z) 0 := by
    intro j
    rw [iteratedDeriv_mul_sub_mul_id_deriv (hH0 μ),
      iteratedDeriv_const_sub_deriv_sub (hF0 μ) (hPan 0 h0)]
    have hser := fastInput_series S h x hx j μ hB
    simp only [cf, map_sub, MvPowerSeries.coeff_C_mul] at hser
    have hHj := hTH j μ hB
    have hFj := hTF (j + 1) μ
    have hPj := hprod j
    rw [cf_coeff_taylorSeries] at hHj hFj
    simp only [cf] at hHj hFj hPj hβ
    have hw := cf_wderiv (imbW S) (PowerSeries.coeff j (inputSer S x)) μ
    simp only [cf] at hw
    rw [hw] at hser
    have hfac : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    have hfac1 : ((j + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (j + 1)).ne'
    rw [div_eq_iff hfac] at hHj hPj
    rw [div_eq_iff hfac1] at hFj
    rw [hHj, hFj, hPj, hβ]
    rw [show imbW S μ = (mixedChartImbalance S μ : ℂ) from rfl] at hser
    rw [Nat.factorial_succ, Nat.cast_mul]
    by_cases hj : j = 0
    · subst hj
      simp only [if_true, Nat.factorial_zero, Nat.cast_one, CharP.cast_eq_zero] at hser ⊢
      linear_combination hser
    · simp only [hj, if_false, map_zero] at hser ⊢
      push_cast
      linear_combination (j.factorial : ℂ) * hser
  exact eqOn_ball_of_iteratedDeriv_eq hLd hRd key (by simpa using hv)

end Hilbert16.MixedLayers
