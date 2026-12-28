import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartBuild
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastInputEquation
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.ChargeSetsLower
import Hilbert16.MixedLayers.Pending.FastInputSeries
import Hilbert16.MixedLayers.Pending.FieldRowVanish
import Hilbert16.MixedLayers.Pending.FieldStateAnalytic
import Hilbert16.MixedLayers.Pending.ProductAnalytic
import Hilbert16.MixedLayers.Pending.TaylorDeriv
import Hilbert16.MixedLayers.Pending.TaylorInputLhs
import Hilbert16.MixedLayers.Pending.TaylorInputRhs
import Hilbert16.MixedLayers.Pending.TaylorProduct
/-!
# The input logarithm and the balanced detuning of a fast chart library are universal

On the chart domain of a cutoff pair, the input logarithm of any compatible fast chart library is the
input-truncated universal input logarithm on the state disk of the library, and its balanced detuning is the
output-truncated universal one: the state Taylor coefficients of the input equation form a triangular system in the
total fast degree, nonresonant on the chart domain, and the balanced state-constant coefficient is the detuning.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : MixedSpec}

theorem chartInput_taylor_field (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) :
    taylorSeries (fun κ => mixedChartField S η κ) = fieldSer S η := by
  unfold taylorSeries fieldSer
  congr 1
  funext j
  congr 1
  funext κ
  by_cases hκ : κ = 0
  · subst hκ
    simp [fastField, mixedChartField_zero_row S h hη j]
  · simp [fastField, hκ]

theorem chartInput_cf_fieldSer_zero (η : ComplexSpace S.ordinaryDimension) (k : ℕ) :
    cf (PowerSeries.coeff k (fieldSer S η)) 0 = 0 := by
  simp [fieldSer, taylorSeries, PowerSeries.coeff_mk, cf_ser, fastField]

theorem chartInput_cf_sub (a b : FastSeries (S.left.count + S.right.count))
    (μ : MixedFastIndex S) : cf (a - b) μ = cf a μ - cf b μ := by
  simp [cf]

theorem chartInput_cf_C_mul (c : ℂ) (s : FastSeries (S.left.count + S.right.count))
    (μ : MixedFastIndex S) : cf (MvPowerSeries.C c * s) μ = c * cf s μ := by
  simp only [cf, MvPowerSeries.coeff_C_mul]

theorem chartInput_coeff_derivative_congr {A B : StateSeries (S.left.count + S.right.count)}
    {κ : MixedFastIndex S} (hk : ∀ k, cf (PowerSeries.coeff k A) κ = cf (PowerSeries.coeff k B) κ)
    (j : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm κ)
        (PowerSeries.coeff j (PowerSeries.derivative A)) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm κ)
        (PowerSeries.coeff j (PowerSeries.derivative B)) := by
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
  have hnat : (↑j + 1 : FastSeries (S.left.count + S.right.count)) =
      MvPowerSeries.C ((j + 1 : ℕ) : ℂ) := by
    rw [map_natCast (MvPowerSeries.C : ℂ →+* FastSeries (S.left.count + S.right.count)) (j + 1)]
    push_cast
    rfl
  simp only [hnat, MvPowerSeries.coeff_mul_C]
  have := hk (j + 1)
  simp only [cf] at this
  rw [this]

theorem chartInput_cf_mul_deriv_congr (η : ComplexSpace S.ordinaryDimension) (μ : MixedFastIndex S)
    {A B : StateSeries (S.left.count + S.right.count)}
    (hAB : ∀ κ : MixedFastIndex S, κ ≤ μ → κ ≠ μ → ∀ k,
      cf (PowerSeries.coeff k A) κ = cf (PowerSeries.coeff k B) κ) (m : ℕ) :
    cf (PowerSeries.coeff m (fieldSer S η * PowerSeries.derivative A)) μ =
      cf (PowerSeries.coeff m (fieldSer S η * PowerSeries.derivative B)) μ := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  simp only [cf, map_sum, MvPowerSeries.coeff_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq_sum : q.1 + q.2 = Finsupp.equivFunOnFinite.symm μ := by
    simpa only [Finset.HasAntidiagonal.mem_antidiagonal] using hq
  by_cases h0 : q.1 = 0
  · have h1 : MvPowerSeries.coeff q.1 (PowerSeries.coeff p.1 (fieldSer S η)) = 0 := by
      have h00 : Finsupp.equivFunOnFinite.symm (0 : MixedFastIndex S) = 0 := by
        ext i
        simp
      have := chartInput_cf_fieldSer_zero (S := S) η p.1
      unfold cf at this
      rw [h00] at this
      rw [h0]
      exact this
    simp [h1]
  · have hq2 : (q.2 : Fin (S.left.count + S.right.count) → ℕ) ≤ μ := by
      intro i
      have hi : q.1 i + q.2 i = μ i := by
        simpa using congrArg (fun d : Fin (S.left.count + S.right.count) →₀ ℕ => d i) hq_sum
      rw [← hi]
      exact Nat.le_add_left _ _
    have hq2ne : (q.2 : Fin (S.left.count + S.right.count) → ℕ) ≠ μ := by
      intro heq
      apply h0
      have hi : q.1 + q.2 = Finsupp.equivFunOnFinite.symm μ := hq_sum
      have hq2' : q.2 = Finsupp.equivFunOnFinite.symm μ := by
        ext i
        simp [heq]
      have hq1 : q.1 = 0 := by
        have := hi
        rw [hq2'] at this
        simpa using this
      exact hq1
    have hkey := chartInput_coeff_derivative_congr (κ := (q.2 : Fin (S.left.count + S.right.count) → ℕ))
      (fun k => hAB _ hq2 hq2ne k) p.2
    simp only [Finsupp.equivFunOnFinite_symm_coe] at hkey
    rw [hkey]

/-- The universal triangular input equation, in the series form that is compared with a chart. -/
theorem chartInput_universal_coeff (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (μ : MixedFastIndex S) (x : MixedChartParameter S) (hx : x ∈ fastBaseDomain S N ρ)
    (hB : mixedChartRightCharge S μ < N) (m : ℕ) :
    ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1) * fastInputCoeff S x.1 x.2.2 μ m =
      (if m = 0 then fastBeta S μ x else 0) -
        ((m : ℂ) + 1) * cf (PowerSeries.coeff (m + 1) (fieldSer S x.2.2)) μ -
        cf (PowerSeries.coeff m (fieldSer S x.2.2 * PowerSeries.derivative (inputSer S x))) μ := by
  have hA := fastInput_series S h x hx m μ (show μ ∈ rightSet S N from hB)
  have hInputCoeff : cf (PowerSeries.coeff m (inputSer S x)) μ = fastInputCoeff S x.1 x.2.2 μ m := by
    simp [inputSer, PowerSeries.coeff_mk, cf_ser]
  have hBeta : cf (if m = 0 then betaSer S x else 0) μ = if m = 0 then fastBeta S μ x else 0 := by
    by_cases hm : m = 0
    · subst hm
      simp [betaSer, cf_ser]
    · simp [hm, cf]
  simp only [chartInput_cf_sub, cf_wderiv, chartInput_cf_C_mul, hInputCoeff, hBeta] at hA
  simp only [imbW] at hA
  linear_combination hA

theorem chartInput_analytic_fiber {N M : ℕ} {a r p : ℝ} (C : MixedFastChart S N M a r p)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * p))
    (κ : MixedFastIndex S) :
    AnalyticOnNhd ℂ (fun z => C.inputLog κ (x, z)) (Metric.ball 0 (4 * r)) := by
  intro z hz
  have hz' : ‖z‖ < 4 * r := by simpa using hz
  exact ((C.input_analytic κ) (x, z) ⟨hx, hz'⟩).comp
    (AnalyticAt.prod analyticAt_const analyticAt_id)

theorem chartInput_eta {N M : ℕ} {p : ℝ} (hp : 16 * p < S.parameterRadius)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * p)) :
    ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius := by
  have h1 : ‖x.2.2 - complexify S.parameterCenter‖ < 4 * p := hx.2.2.2.1
  have h0 := norm_nonneg (x.2.2 - complexify S.parameterCenter)
  have hp0 : 0 < p := by linarith
  linarith

/-- The chart's state Taylor coefficients satisfy the input equation as a series identity. -/
theorem chartInput_chart_coeff (h : S.damped = true) {N M : ℕ} {a r p : ℝ}
    (C : MixedFastChart S N M a r p) (hr : 0 < r) (hrS : 16 * r < S.stateRadius)
    (hp : 16 * p < S.parameterRadius)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * p))
    {μ : MixedFastIndex S} (hB : mixedChartRightCharge S μ < N) (m : ℕ) :
    ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1) *
        cf (PowerSeries.coeff m (taylorSeries (fun κ z => C.inputLog κ (x, z)))) μ =
      (if m = 0 then C.beta μ x else 0) -
        ((m : ℂ) + 1) * cf (PowerSeries.coeff (m + 1) (fieldSer S x.2.2)) μ -
        cf (PowerSeries.coeff m (fieldSer S x.2.2 * PowerSeries.derivative
          (taylorSeries (fun κ z => C.inputLog κ (x, z))))) μ := by
  have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius := chartInput_eta hp hx
  have hsR : 0 < S.stateRadius := by linarith
  have hG0 : ∀ κ, AnalyticAt ℂ (fun z => C.inputLog κ (x, z)) 0 :=
    fun κ => chartInput_analytic_fiber (r := r) C hx κ 0 (Metric.mem_ball_self (by linarith))
  have hF0 : ∀ κ, AnalyticAt ℂ (fun z => mixedChartField S x.2.2 κ z) 0 :=
    fun κ => mixedChartField_state_analytic S h hη κ 0 (Metric.mem_ball_self hsR)
  have hG'0 : ∀ κ, AnalyticAt ℂ (fun z => deriv (fun z => C.inputLog κ (x, z)) z) 0 :=
    fun κ => (hG0 κ).deriv
  have hP0 : AnalyticAt ℂ (fun z => mixedCoefficientProduct
      (fun ν => mixedChartField S x.2.2 ν z) (fun ν => deriv (fun z => C.inputLog ν (x, z)) z) μ) 0 := by
    apply analyticOnNhd_mixedCoefficientProduct (U := Metric.ball 0 (4 * r))
      (a := fun ν z => mixedChartField S x.2.2 ν z)
      (b := fun ν z => deriv (fun z => C.inputLog ν (x, z)) z)
    · intro ν _ z hz
      exact mixedChartField_state_analytic S h hη ν z
        (Metric.ball_subset_ball (by linarith) hz)
    · intro ν _ z hz
      exact ((chartInput_analytic_fiber (r := r) C hx ν).deriv) z hz
    · exact Metric.mem_ball_self (by linarith)
  have hode : ∀ j : ℕ,
      ((mixedChartImbalance S μ : ℂ) - (j : ℂ) * x.1) *
          iteratedDeriv j (fun z => C.inputLog μ (x, z)) 0 =
        (if j = 0 then C.beta μ x else 0) -
          iteratedDeriv (j + 1) (fun z => mixedChartField S x.2.2 μ z) 0 -
          iteratedDeriv j (fun z => mixedCoefficientProduct
            (fun ν => mixedChartField S x.2.2 ν z)
            (fun ν => deriv (fun z => C.inputLog ν (x, z)) z) μ) 0 := by
    intro j
    have hev : (fun z => (mixedChartImbalance S μ : ℂ) * C.inputLog μ (x, z) -
          x.1 * z * deriv (fun z => C.inputLog μ (x, z)) z) =ᶠ[nhds 0]
        (fun z => C.beta μ x - deriv (fun z => mixedChartField S x.2.2 μ z) z -
          mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν z)
            (fun ν => deriv (fun z => C.inputLog ν (x, z)) z) μ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 4 * r by linarith)] with z hz
      have hz' : ‖z‖ < 4 * r := by simpa using hz
      exact C.input_equation μ x z hx hz' hB
    have h2 := hev.iteratedDeriv_eq j
    have e1 := iteratedDeriv_mul_sub_mul_id_deriv (g := fun z => C.inputLog μ (x, z)) (hG0 μ)
      (mixedChartImbalance S μ : ℂ) x.1 j
    have e3 := iteratedDeriv_const_sub_deriv_sub (f := fun z => mixedChartField S x.2.2 μ z)
      (p := fun z => mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν z)
        (fun ν => deriv (fun z => C.inputLog ν (x, z)) z) μ) (hF0 μ) hP0 (C.beta μ x) j
    rw [e1, e3] at h2
    exact h2
  have e1 : cf (PowerSeries.coeff m (taylorSeries (fun κ z => C.inputLog κ (x, z)))) μ =
      iteratedDeriv m (fun z => C.inputLog μ (x, z)) 0 / (m.factorial : ℂ) :=
    cf_coeff_taylorSeries (fun κ z => C.inputLog κ (x, z)) m μ
  have e2 : cf (PowerSeries.coeff (m + 1) (fieldSer S x.2.2)) μ =
      iteratedDeriv (m + 1) (fun z => mixedChartField S x.2.2 μ z) 0 /
        ((m + 1).factorial : ℂ) := by
    rw [← chartInput_taylor_field h hη]
    exact cf_coeff_taylorSeries (fun κ z => mixedChartField S x.2.2 κ z) (m + 1) μ
  have hprod := taylorSeries_product (A := fun κ z => mixedChartField S x.2.2 κ z)
    (B := fun κ z => deriv (fun z => C.inputLog κ (x, z)) z) (fun κ => hF0 κ) (fun κ => hG'0 κ)
  rw [taylorSeries_deriv (fun κ z => C.inputLog κ (x, z))] at hprod
  have e3 : cf (PowerSeries.coeff m (fieldSer S x.2.2 * PowerSeries.derivative
      (taylorSeries (fun κ z => C.inputLog κ (x, z))))) μ =
      iteratedDeriv m (fun z => mixedCoefficientProduct
        (fun ν => mixedChartField S x.2.2 ν z)
        (fun ν => deriv (fun z => C.inputLog ν (x, z)) z) μ) 0 / (m.factorial : ℂ) := by
    rw [← chartInput_taylor_field h hη, ← hprod]
    exact cf_coeff_taylorSeries (fun κ z => mixedCoefficientProduct
        (fun ν => mixedChartField S x.2.2 ν z)
        (fun ν => deriv (fun z => C.inputLog ν (x, z)) z) κ) m μ
  rw [e1, e2, e3]
  have hj := hode m
  have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hfac1 : ((m + 1).factorial : ℂ) = ((m : ℂ) + 1) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac1]
  by_cases hm : m = 0
  · subst hm
    simp at hj ⊢
    field_simp
    linear_combination hj
  · simp only [hm, if_false, zero_sub] at hj ⊢
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp
    linear_combination hj

theorem chartInput_degree_lt {n : ℕ} {κ μ : Fin n → ℕ} (hle : κ ≤ μ) (hne : κ ≠ μ) :
    additiveFastDegree κ < additiveFastDegree μ := by
  unfold additiveFastDegree
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hle i) hi⟩

/-- Nonresonance of the input equation: below the input cutoff and in the domain, the coefficient
`imbalance - m x₁` never vanishes for `m ≥ 1`. -/
theorem chartInput_nonres (h : S.damped = true) {N : ℕ} (hN : 1 ≤ N) {x : MixedChartParameter S}
    (hx1 : 64 * ((N : ℝ) + 1) < ‖x.1‖) (hx2 : -‖x.1‖ / 2 < x.1.re)
    {μ : MixedFastIndex S} (hB : mixedChartRightCharge S μ < N) {m : ℕ} (hm : 1 ≤ m) :
    (mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1 ≠ 0 := by
  intro heq
  have hleft : 0 ≤ mixedChartLeftCharge S μ := by
    simp only [mixedChartLeftCharge, mixedLeftCost, Bool.false_eq_true, ↓reduceIte]
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (le_of_lt ((S.damped_rates h).1 j).2.1) (Nat.cast_nonneg _)
  have hq : mixedChartImbalance S μ < (N : ℚ) := by
    have hBq : mixedChartRightCharge S μ < (N : ℚ) := by exact_mod_cast hB
    unfold mixedChartImbalance
    linarith
  have hr : ((mixedChartImbalance S μ : ℚ) : ℝ) < (N : ℝ) := by exact_mod_cast hq
  have heq' : ((mixedChartImbalance S μ : ℚ) : ℂ) = (m : ℂ) * x.1 := sub_eq_zero.mp heq
  have h1 := congrArg Complex.re heq'
  have h2 := congrArg Complex.im heq'
  simp only [Complex.ratCast_re, Complex.ratCast_im, Complex.mul_re, Complex.mul_im,
    Complex.natCast_re, Complex.natCast_im] at h1 h2
  have hre : ((mixedChartImbalance S μ : ℚ) : ℝ) = (m : ℝ) * x.1.re := by linarith
  have him : (m : ℝ) * x.1.im = 0 := by linarith
  have him' : x.1.im = 0 := by
    rcases mul_eq_zero.mp him with h0 | h0
    · exfalso
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    · exact h0
  have hxeq : x.1 = (x.1.re : ℂ) := Complex.ext (by simp) (by simp [him'])
  have hnorm : ‖x.1‖ = |x.1.re| := by
    conv_lhs => rw [hxeq]
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm] at hx1 hx2
  rcases le_or_gt 0 x.1.re with ha | ha
  · rw [abs_of_nonneg ha] at hx1
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [mul_nonneg (sub_nonneg.mpr hm1) ha]
  · rw [abs_of_neg ha] at hx1 hx2
    linarith

/-- Strong induction on the fast degree: the chart's state Taylor coefficients equal the universal
ones below the input cutoff. -/
theorem chartInput_uniq (h : S.damped = true) {N M : ℕ} {a r p : ℝ}
    (C : MixedFastChart S N M a r p) (hr : 0 < r) (hrS : 16 * r < S.stateRadius)
    (hp : 16 * p < S.parameterRadius) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * p)) (hN : 1 ≤ N) :
    ∀ d : ℕ, ∀ μ : MixedFastIndex S, additiveFastDegree μ = d → mixedChartRightCharge S μ < N →
      ∀ m : ℕ, cf (PowerSeries.coeff m (taylorSeries (fun κ z => C.inputLog κ (x, z)))) μ =
        cf (PowerSeries.coeff m (inputSer S x)) μ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro μ hμd hB m
  have hAB : ∀ κ : MixedFastIndex S, κ ≤ μ → κ ≠ μ → ∀ k,
      cf (PowerSeries.coeff k (taylorSeries (fun κ z => C.inputLog κ (x, z)))) κ =
        cf (PowerSeries.coeff k (inputSer S x)) κ := by
    intro κ hκ hκne k
    have hκB : mixedChartRightCharge S κ < N := (chargeSets_isLowerSet S h N).2 hκ hB
    exact ih (additiveFastDegree κ) (by have := chartInput_degree_lt hκ hκne; omega) κ rfl hκB k
  have hprod := chartInput_cf_mul_deriv_congr x.2.2 μ hAB m
  have hIS : cf (PowerSeries.coeff m (inputSer S x)) μ = fastInputCoeff S x.1 x.2.2 μ m := by
    simp [inputSer, PowerSeries.coeff_mk, cf_ser]
  have hCI := chartInput_chart_coeff h C hr hrS hp hx (μ := μ) hB m
  have hUI := chartInput_universal_coeff h μ x (mixedFastChartDomain_subset_base S N M _ hx) hB m
  have hdiff : ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1) *
      (cf (PowerSeries.coeff m (taylorSeries (fun κ z => C.inputLog κ (x, z)))) μ -
        fastInputCoeff S x.1 x.2.2 μ m) =
      if m = 0 then C.beta μ x - fastBeta S μ x else 0 := by
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte] at hCI hUI ⊢
      push_cast at hCI hUI ⊢
      linear_combination hCI - hUI - hprod
    · simp only [hm, ↓reduceIte] at hCI hUI ⊢
      linear_combination hCI - hUI - hprod
  rw [hIS]
  by_cases hI : mixedChartImbalance S μ = 0
  · have hIc : (mixedChartImbalance S μ : ℂ) = 0 := by simp [hI]
    have hG0 : cf (PowerSeries.coeff 0 (taylorSeries (fun κ z => C.inputLog κ (x, z)))) μ = 0 := by
      rw [cf_coeff_taylorSeries]
      simp [C.input_balanced μ x hI]
    by_cases hm : m = 0
    · subst hm
      rw [hG0]
      exact (fastInputCoeff_balanced_zero _ _ hI).symm
    · have hne := chartInput_nonres h hN hx.1 hx.2.1 hB (Nat.one_le_iff_ne_zero.mpr hm)
      rw [if_neg hm] at hdiff
      have h3 := (mul_eq_zero.mp hdiff).resolve_left hne
      exact sub_eq_zero.mp h3
  · have hβ : C.beta μ x = 0 := by
      by_cases hμ : μ = 0
      · exact C.beta_support μ x (Or.inr (Or.inr hμ))
      · exact C.beta_support μ x (Or.inl hI)
    have hβU : fastBeta S μ x = 0 := by
      simp [fastBeta, hI]
    have hIc : (mixedChartImbalance S μ : ℂ) ≠ 0 := by
      exact_mod_cast hI
    by_cases hm : m = 0
    · subst hm
      rw [hβ, hβU] at hdiff
      simp only [sub_self, ↓reduceIte, Nat.cast_zero, zero_mul, sub_zero] at hdiff
      have h3 := (mul_eq_zero.mp hdiff).resolve_left hIc
      exact sub_eq_zero.mp h3
    · have hne := chartInput_nonres h hN hx.1 hx.2.1 hB (Nat.one_le_iff_ne_zero.mpr hm)
      rw [if_neg hm] at hdiff
      have h3 := (mul_eq_zero.mp hdiff).resolve_left hne
      exact sub_eq_zero.mp h3


/-- On the chart domain of a cutoff pair, the input logarithm of a fast chart library is the input-truncated
universal input logarithm on the library's state disk, and its balanced detuning is the output-truncated universal
detuning. Source: `08-mixed.tex:830–864,1391–1400`. -/
theorem mixedFastChart_input_eq_trunc (h : S.damped = true) (Φ : MixedFastChartLibrary S)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) (μ : MixedFastIndex S) :
    (∀ v : ℂ, ‖v‖ < 4 * Φ.stateRadius →
      (Φ.chart N M hN hM).inputLog μ (x, v) = rightTruncState S N (fastInputLog S) μ (x, v)) ∧
    (Φ.chart N M hN hM).beta μ x = leftTrunc S N (fastBeta S) μ x := by
  have hr : 0 < Φ.stateRadius := Φ.state_positive
  have hrS : 16 * Φ.stateRadius < S.stateRadius := Φ.state_inside
  have hp : 16 * Φ.parameterRadius < S.parameterRadius := Φ.parameter_inside
  have hu := chartInput_uniq h (Φ.chart N M hN hM) hr hrS hp hx hN
  have hxb := mixedFastChartDomain_subset_base S N M _ hx
  constructor
  · intro v hv
    by_cases hB : mixedChartRightCharge S μ < N
    · rw [rightTruncState_of_lt hB]
      have hdiffG : DifferentiableOn ℂ (fun z => (Φ.chart N M hN hM).inputLog μ (x, z))
          (Metric.ball 0 (4 * Φ.stateRadius)) :=
        (chartInput_analytic_fiber (Φ.chart N M hN hM) hx μ).differentiableOn
      have hzb : v ∈ Metric.ball (0 : ℂ) (4 * Φ.stateRadius) := by simpa using hv
      have hsum := Complex.hasSum_taylorSeries_on_ball hdiffG hzb
      have hcoef : ∀ m : ℕ, ((m.factorial : ℂ))⁻¹ • (v - 0) ^ m •
          iteratedDeriv m (fun z => (Φ.chart N M hN hM).inputLog μ (x, z)) 0 =
            fastInputCoeff S x.1 x.2.2 μ m * v ^ m := by
        intro m
        have hc : iteratedDeriv m (fun z => (Φ.chart N M hN hM).inputLog μ (x, z)) 0 /
            (m.factorial : ℂ) = fastInputCoeff S x.1 x.2.2 μ m := by
          rw [← cf_coeff_taylorSeries (fun κ z => (Φ.chart N M hN hM).inputLog κ (x, z)) m μ,
            hu (additiveFastDegree μ) μ rfl hB m]
          simp [inputSer, PowerSeries.coeff_mk, cf_ser]
        rw [← hc]
        simp only [smul_eq_mul, sub_zero]
        ring
      have hfun : (fun m : ℕ => fastInputCoeff S x.1 x.2.2 μ m * v ^ m) =
          (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (v - 0) ^ n •
            iteratedDeriv n (fun z => (Φ.chart N M hN hM).inputLog μ (x, z)) 0) := by
        funext m
        rw [hcoef m]
      have hsum' : HasSum (fun m : ℕ => fastInputCoeff S x.1 x.2.2 μ m * v ^ m)
          ((Φ.chart N M hN hM).inputLog μ (x, v)) := by
        rw [hfun]
        exact hsum
      show (Φ.chart N M hN hM).inputLog μ (x, v) =
        ∑' m : ℕ, fastInputCoeff S x.1 x.2.2 μ m * v ^ m
      exact hsum'.tsum_eq.symm
    · simp [rightTruncState, hB, (Φ.chart N M hN hM).input_support μ x v hB]
  · by_cases hA : mixedChartLeftCharge S μ < N
    · rw [leftTrunc_of_lt hA]
      by_cases hbal : μ ≠ 0 ∧ mixedChartImbalance S μ = 0
      · obtain ⟨hμ0, hI⟩ := hbal
        have hBr : mixedChartRightCharge S μ < N := by
          have hRL : mixedChartRightCharge S μ = mixedChartLeftCharge S μ := by
            unfold mixedChartImbalance at hI
            linarith
          rw [hRL]
          exact hA
        have hCI := chartInput_chart_coeff h (Φ.chart N M hN hM) hr hrS hp hx hBr 0
        have hUI := chartInput_universal_coeff h μ x hxb hBr 0
        have hpr := chartInput_cf_mul_deriv_congr x.2.2 μ
          (fun κ hκ _ k => hu (additiveFastDegree κ) κ rfl
            ((chargeSets_isLowerSet S h N).2 hκ hBr) k) 0
        have hI' : (mixedChartImbalance S μ : ℂ) = 0 := by simp [hI]
        simp only [↓reduceIte] at hCI
        push_cast at hCI hUI
        linear_combination hUI - hCI + hpr +
          (cf (PowerSeries.coeff 0 (taylorSeries (fun κ z => (Φ.chart N M hN hM).inputLog κ (x, z)))) μ -
            fastInputCoeff S x.1 x.2.2 μ 0) * hI'
      · have hβC : (Φ.chart N M hN hM).beta μ x = 0 := by
          by_cases hμ : μ = 0
          · exact (Φ.chart N M hN hM).beta_support μ x (Or.inr (Or.inr hμ))
          · exact (Φ.chart N M hN hM).beta_support μ x
              (Or.inl (fun hI => hbal ⟨hμ, hI⟩))
        have hβU : fastBeta S μ x = 0 := by
          simp [fastBeta, hbal]
        rw [hβC, hβU]
    · rw [leftTrunc_of_not_lt hA]
      exact (Φ.chart N M hN hM).beta_support μ x (Or.inr (Or.inl hA))

end Hilbert16.MixedLayers
