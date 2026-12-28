import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartStateArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastBetaOutput
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastInputEquation
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastLinearNormalization
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.AgreeMul
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.ChargeSetsLower
import Hilbert16.MixedLayers.Pending.CompositionCongr
import Hilbert16.MixedLayers.Pending.CompositionCongrStrict
import Hilbert16.MixedLayers.Pending.CompositionSeries
import Hilbert16.MixedLayers.Pending.FastFiberOneSeries
import Hilbert16.MixedLayers.Pending.FastGraphDivisor
import Hilbert16.MixedLayers.Pending.FastGraphEquation
import Hilbert16.MixedLayers.Pending.FastInputSeries
import Hilbert16.MixedLayers.Pending.FastSeedSeries
import Hilbert16.MixedLayers.Pending.FastUnitConstants
import Hilbert16.MixedLayers.Pending.FieldRowVanish
import Hilbert16.MixedLayers.Pending.FieldStateAnalytic
import Hilbert16.MixedLayers.Pending.ImbalanceAdditive
import Hilbert16.MixedLayers.Pending.InputUnitTaylor
import Hilbert16.MixedLayers.Pending.OperationSeries
import Hilbert16.MixedLayers.Pending.ProductAnalytic
import Hilbert16.MixedLayers.Pending.ProductCongr
import Hilbert16.MixedLayers.Pending.ProductSeries
import Hilbert16.MixedLayers.Pending.ScompInverse
import Hilbert16.MixedLayers.Pending.TaylorDeriv
import Hilbert16.MixedLayers.Pending.TaylorInputLhs
import Hilbert16.MixedLayers.Pending.TaylorInputRhs
import Hilbert16.MixedLayers.Pending.TaylorProduct
import Hilbert16.MixedLayers.Pending.ToStateMul
import Hilbert16.MixedLayers.Pending.VcompCongr
import Hilbert16.MixedLayers.Pending.VcompTrunc
import Hilbert16.MixedLayers.Pending.WderivExp
import Hilbert16.MixedLayers.Pending.WderivMul
import Hilbert16.MixedLayers.Weighted.Pending.FastChartUniversalGraph
import Hilbert16.MixedLayers.Weighted.Pending.FastChartUniversalInput
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# The linear output fiber of a fast chart library is universal

On the chart domain of a cutoff pair, the linear output fiber of any compatible fast chart library is the
output-truncated universal one: off balance the linear equation determines it through the stipulated inverse of the
imbalance, and on balance the balanced normalization determines it.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : MixedSpec}

/-- A coefficient of the finite fast polynomial below the top index reads the array there. -/
private theorem fiberOne_coeff_le {n : ℕ} (a : (Fin n → ℕ) → ℂ) (μ : Fin n → ℕ)
    (q : Fin n →₀ ℕ) (hq : q ≤ Finsupp.equivFunOnFinite.symm μ) :
    (Hilbert16.Blueprint.Elimination.finiteFastPolynomial (additiveFastDegree μ) a).coeff q =
      a (fun i => q i) := by
  rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
  have hdeg : (∑ i, q i) ≤ additiveFastDegree μ := by
    calc
      (∑ i, q i) ≤ ∑ i : Fin n, (Finsupp.equivFunOnFinite.symm μ) i := Finset.sum_le_sum fun i _ => hq i
      _ = additiveFastDegree μ := by simp [additiveFastDegree]
  rw [if_pos hdeg]

/-- Two coefficient products agree at an index once the second factors agree strictly below it: the
difference is the constant coefficient of the first factor times the difference at the index. -/
private theorem fiberOne_product_sub {n : ℕ} (a b c : (Fin n → ℕ) → ℂ) (μ : Fin n → ℕ)
    (hbc : ∀ q : Fin n → ℕ, q ≤ μ → q ≠ μ → b q = c q) :
    mixedCoefficientProduct a b μ - mixedCoefficientProduct a c μ = a 0 * (b μ - c μ) := by
  classical
  unfold mixedCoefficientProduct
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem ((0 : Fin n →₀ ℕ), Finsupp.equivFunOnFinite.symm μ) ?_ ?_]
  · have h00 : (fun i => (0 : Fin n →₀ ℕ) i) = (0 : Fin n → ℕ) := by
      funext i
      simp
    have hμ : (fun i => (Finsupp.equivFunOnFinite.symm μ) i) = μ := by
      funext i
      simp
    rw [fiberOne_coeff_le a μ 0 (by simp), fiberOne_coeff_le b μ _ le_rfl,
      fiberOne_coeff_le c μ _ le_rfl, h00, hμ]
    ring
  · rw [Finset.HasAntidiagonal.mem_antidiagonal]
    simp
  · intro pq hpq hne
    rcases pq with ⟨p, q⟩
    have hsum : p + q = Finsupp.equivFunOnFinite.symm μ := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    have hq_ne : q ≠ Finsupp.equivFunOnFinite.symm μ := by
      intro hq
      apply hne
      rw [hq] at hsum
      have hp0 : p = 0 := by simpa using hsum
      rw [hp0, hq]
    have hq_le : q ≤ Finsupp.equivFunOnFinite.symm μ := by
      rw [← hsum]
      exact le_add_left le_rfl
    have hq_le' : (fun i => q i) ≤ μ := fun i => by simpa using hq_le i
    have hq_ne' : (fun i => q i) ≠ μ := by
      intro e
      apply hq_ne
      ext i
      simpa using congrFun e i
    rw [fiberOne_coeff_le b μ q hq_le, fiberOne_coeff_le c μ q hq_le, hbc _ hq_le' hq_ne']
    ring

/-- Degree is strictly monotone along strictly smaller indices. -/
private theorem fiberOne_degree_lt {S : MixedSpec} {ν μ : MixedFastIndex S}
    (hνμ : ν ≤ μ) (hne : ν ≠ μ) : additiveFastDegree ν < additiveFastDegree μ := by
  unfold additiveFastDegree
  apply Finset.sum_lt_sum
  · intro i _
    exact hνμ i
  · have hcoord : ∃ i, ν i < μ i := by
      by_contra hn
      apply hne
      funext i
      exact le_antisymm (hνμ i) (le_of_not_gt (fun hlt => hn ⟨i, hlt⟩))
    obtain ⟨i, hi⟩ := hcoord
    exact ⟨i, Finset.mem_univ i, hi⟩

/-- The finite polynomial of the zero degree is the constant coefficient. -/
private theorem fiberOne_finitePoly_zero {n : ℕ} (a : (Fin n → ℕ) → ℂ) :
    Hilbert16.Blueprint.Elimination.finiteFastPolynomial 0 a = MvPolynomial.C (a 0) := by
  have hidx : Finsupp.equivFunOnFinite.symm (fun _ : Fin n => 0) = 0 := by
    ext i
    simp
  simp [Hilbert16.Blueprint.Elimination.finiteFastPolynomial, hidx]
  rfl

/-- The state composition at the zero index reads the zero Taylor coefficient. -/
private theorem fiberOne_stateComposition_zero (S : MixedSpec)
    (F : MixedFastIndex S → ℂ → ℂ) (φ : MixedFastIndex S → ℂ) :
    mixedStateComposition S F φ 0 = F 0 0 := by
  have hdegree : additiveFastDegree (0 : MixedFastIndex S) = 0 := by
    simp [additiveFastDegree]
  have hTaylor : mixedStateTaylorPolynomial S F 0 = MvPolynomial.C (F 0 0) := by
    unfold mixedStateTaylorPolynomial
    rw [fiberOne_finitePoly_zero]
    simp
    rfl
  unfold mixedStateComposition
  simp only [hdegree, hTaylor]
  have hidxFast : Finsupp.equivFunOnFinite.symm
      (0 : MixedFastIndex S) = 0 := by
    ext i
    simp
  simp
  intro h
  exact (h hidxFast.symm).elim

/-- An analytic operation at a zero constant term reads the value there. -/
private theorem fiberOne_coeffAnalytic_zero {n : ℕ} (f : ℂ → ℂ) (a : (Fin n → ℕ) → ℂ) :
    mixedCoefficientAnalytic f a (0 : Fin n → ℕ) = f (a 0) := by
  unfold mixedCoefficientAnalytic
  have hidx : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
    ext i
    simp
  rw [hidx]
  simp [additiveFastDegree]

/-- The input unit at the zero index is one when the input logarithm vanishes at the zero index. -/
private theorem fiberOne_inputUnit_zero (S : MixedSpec) (H : MixedChartStateArray S)
    (x : MixedChartParameter S) (v : ℂ) (hH : H 0 (x, v) = 0) :
    mixedInputUnit H x v (0 : MixedFastIndex S) = 1 := by
  simp [mixedInputUnit, fiberOne_coeffAnalytic_zero, hH]

/-- On the chart domain of a cutoff pair, the output graph of a fast chart library is the output-truncated
universal graph. Source: `08-mixed.tex:770–815,1391–1400`. -/
private theorem fiberOne_graph_eq_leftTrunc (h : S.damped = true) (Φ : MixedFastChartLibrary S)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) (μ : MixedFastIndex S) :
    (Φ.chart N M hN hM).graph μ x = leftTrunc S N (fastGraph S) μ x := by
  have hρ : 4 * Φ.parameterRadius ≤ S.parameterRadius := by
    have h16 := Φ.parameter_inside
    have hp := Φ.parameter_positive
    linarith
  have hxbase : x ∈ fastBaseDomain S N (4 * Φ.parameterRadius) :=
    mixedFastChartDomain_subset_base S N M _ hx
  have hclaim : ∀ r (μ : MixedFastIndex S), additiveFastDegree μ = r →
      (Φ.chart N M hN hM).graph μ x = leftTrunc S N (fastGraph S) μ x := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro μ hr
      by_cases hA : mixedChartLeftCharge S μ < N
      · have heqU := fastGraph_equation S h hρ μ x hxbase hA
        have heqC := (Φ.chart N M hN hM).graph_equation μ x hx hA
        have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
          lt_of_lt_of_le hxbase.2.2.2 hρ
        have hcomp : mixedStateComposition S (mixedChartField S x.2.2)
            (fun ν => (Φ.chart N M hN hM).graph ν x) μ =
            mixedStateComposition S (mixedChartField S x.2.2)
              (fun ν => leftTrunc S N (fastGraph S) ν x) μ := by
          apply mixedStateComposition_congr_strict
          · intro j
            exact mixedChartField_zero_row S h hη j
          · intro ν hνμ hne
            have hlt : additiveFastDegree ν < r := by
              simpa [hr] using fiberOne_degree_lt hνμ hne
            exact ih (additiveFastDegree ν) hlt ν rfl
        have hdiv : (mixedChartImbalance S μ : ℂ) + x.1 ≠ 0 := by
          have hxnorm : 0 < ‖x.1‖ := lt_trans (by positivity) hx.1
          have hhalf : 0 < ‖x.1‖ / 2 := div_pos hxnorm (by norm_num)
          have hnorm : 0 < ‖(mixedChartImbalance S μ : ℂ) + x.1‖ :=
            lt_of_lt_of_le hhalf (fastGraph_divisor S h hxbase hA)
          exact norm_pos_iff.mp hnorm
        have hmul : ((mixedChartImbalance S μ : ℂ) + x.1) * (Φ.chart N M hN hM).graph μ x =
            ((mixedChartImbalance S μ : ℂ) + x.1) * leftTrunc S N (fastGraph S) μ x := by
          rw [heqC, heqU, hcomp]
        exact mul_left_cancel₀ hdiv hmul
      · have h0c : (Φ.chart N M hN hM).graph μ x = 0 :=
          (Φ.chart N M hN hM).graph_support μ x hA
        have h0u : leftTrunc S N (fastGraph S) μ x = 0 := by
          simp [leftTrunc, hA]
        rw [h0c, h0u]
  exact hclaim _ μ rfl


private theorem fiberOne_chartInput_taylor_field (h : S.damped = true)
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

private theorem fiberOne_chartInput_cf_fieldSer_zero (η : ComplexSpace S.ordinaryDimension) (k : ℕ) :
    cf (PowerSeries.coeff k (fieldSer S η)) 0 = 0 := by
  simp [fieldSer, taylorSeries, PowerSeries.coeff_mk, cf_ser, fastField]

private theorem fiberOne_chartInput_cf_sub (a b : FastSeries (S.left.count + S.right.count))
    (μ : MixedFastIndex S) : cf (a - b) μ = cf a μ - cf b μ := by
  simp [cf]

private theorem fiberOne_chartInput_cf_C_mul (c : ℂ) (s : FastSeries (S.left.count + S.right.count))
    (μ : MixedFastIndex S) : cf (MvPowerSeries.C c * s) μ = c * cf s μ := by
  simp only [cf, MvPowerSeries.coeff_C_mul]

private theorem fiberOne_chartInput_coeff_derivative_congr {A B : StateSeries (S.left.count + S.right.count)}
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

private theorem fiberOne_chartInput_cf_mul_deriv_congr (η : ComplexSpace S.ordinaryDimension) (μ : MixedFastIndex S)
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
      have := fiberOne_chartInput_cf_fieldSer_zero (S := S) η p.1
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
    have hkey := fiberOne_chartInput_coeff_derivative_congr (κ := (q.2 : Fin (S.left.count + S.right.count) → ℕ))
      (fun k => hAB _ hq2 hq2ne k) p.2
    simp only [Finsupp.equivFunOnFinite_symm_coe] at hkey
    rw [hkey]

/-- The universal triangular input equation, in the series form that is compared with a chart. -/
private theorem fiberOne_chartInput_universal_coeff (h : S.damped = true) {N : ℕ} {ρ : ℝ}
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
  simp only [fiberOne_chartInput_cf_sub, cf_wderiv, fiberOne_chartInput_cf_C_mul, hInputCoeff, hBeta] at hA
  simp only [imbW] at hA
  linear_combination hA

private theorem fiberOne_chartInput_analytic_fiber {N M : ℕ} {a r p : ℝ} (C : MixedFastChart S N M a r p)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * p))
    (κ : MixedFastIndex S) :
    AnalyticOnNhd ℂ (fun z => C.inputLog κ (x, z)) (Metric.ball 0 (4 * r)) := by
  intro z hz
  have hz' : ‖z‖ < 4 * r := by simpa using hz
  exact ((C.input_analytic κ) (x, z) ⟨hx, hz'⟩).comp
    (AnalyticAt.prod analyticAt_const analyticAt_id)

private theorem fiberOne_chartInput_eta {N M : ℕ} {p : ℝ} (hp : 16 * p < S.parameterRadius)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * p)) :
    ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius := by
  have h1 : ‖x.2.2 - complexify S.parameterCenter‖ < 4 * p := hx.2.2.2.1
  have h0 := norm_nonneg (x.2.2 - complexify S.parameterCenter)
  have hp0 : 0 < p := by linarith
  linarith

/-- The chart's state Taylor coefficients satisfy the input equation as a series identity. -/
private theorem fiberOne_chartInput_chart_coeff (h : S.damped = true) {N M : ℕ} {a r p : ℝ}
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
  have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius := fiberOne_chartInput_eta hp hx
  have hsR : 0 < S.stateRadius := by linarith
  have hG0 : ∀ κ, AnalyticAt ℂ (fun z => C.inputLog κ (x, z)) 0 :=
    fun κ => fiberOne_chartInput_analytic_fiber (r := r) C hx κ 0 (Metric.mem_ball_self (by linarith))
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
      exact ((fiberOne_chartInput_analytic_fiber (r := r) C hx ν).deriv) z hz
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
    rw [← fiberOne_chartInput_taylor_field h hη]
    exact cf_coeff_taylorSeries (fun κ z => mixedChartField S x.2.2 κ z) (m + 1) μ
  have hprod := taylorSeries_product (A := fun κ z => mixedChartField S x.2.2 κ z)
    (B := fun κ z => deriv (fun z => C.inputLog κ (x, z)) z) (fun κ => hF0 κ) (fun κ => hG'0 κ)
  rw [taylorSeries_deriv (fun κ z => C.inputLog κ (x, z))] at hprod
  have e3 : cf (PowerSeries.coeff m (fieldSer S x.2.2 * PowerSeries.derivative
      (taylorSeries (fun κ z => C.inputLog κ (x, z))))) μ =
      iteratedDeriv m (fun z => mixedCoefficientProduct
        (fun ν => mixedChartField S x.2.2 ν z)
        (fun ν => deriv (fun z => C.inputLog ν (x, z)) z) μ) 0 / (m.factorial : ℂ) := by
    rw [← fiberOne_chartInput_taylor_field h hη, ← hprod]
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

private theorem fiberOne_chartInput_degree_lt {n : ℕ} {κ μ : Fin n → ℕ} (hle : κ ≤ μ) (hne : κ ≠ μ) :
    additiveFastDegree κ < additiveFastDegree μ := by
  unfold additiveFastDegree
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hle i) hi⟩

/-- Nonresonance of the input equation: below the input cutoff and in the domain, the coefficient
`imbalance - m x₁` never vanishes for `m ≥ 1`. -/
private theorem fiberOne_chartInput_nonres (h : S.damped = true) {N : ℕ} (hN : 1 ≤ N) {x : MixedChartParameter S}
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
private theorem fiberOne_chartInput_uniq (h : S.damped = true) {N M : ℕ} {a r p : ℝ}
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
    exact ih (additiveFastDegree κ) (by have := fiberOne_chartInput_degree_lt hκ hκne; omega) κ rfl hκB k
  have hprod := fiberOne_chartInput_cf_mul_deriv_congr x.2.2 μ hAB m
  have hIS : cf (PowerSeries.coeff m (inputSer S x)) μ = fastInputCoeff S x.1 x.2.2 μ m := by
    simp [inputSer, PowerSeries.coeff_mk, cf_ser]
  have hCI := fiberOne_chartInput_chart_coeff h C hr hrS hp hx (μ := μ) hB m
  have hUI := fiberOne_chartInput_universal_coeff h μ x (mixedFastChartDomain_subset_base S N M _ hx) hB m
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
    · have hne := fiberOne_chartInput_nonres h hN hx.1 hx.2.1 hB (Nat.one_le_iff_ne_zero.mpr hm)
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
    · have hne := fiberOne_chartInput_nonres h hN hx.1 hx.2.1 hB (Nat.one_le_iff_ne_zero.mpr hm)
      rw [if_neg hm] at hdiff
      have h3 := (mul_eq_zero.mp hdiff).resolve_left hne
      exact sub_eq_zero.mp h3



/-- On the chart domain of a cutoff pair, the input logarithm of a fast chart library is the input-truncated
universal input logarithm on the library's state disk, and its balanced detuning is the output-truncated universal
detuning. Source: `08-mixed.tex:830–864,1391–1400`. -/
private theorem fiberOne_input_eq_trunc (h : S.damped = true) (Φ : MixedFastChartLibrary S)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) (μ : MixedFastIndex S) :
    (∀ v : ℂ, ‖v‖ < 4 * Φ.stateRadius →
      (Φ.chart N M hN hM).inputLog μ (x, v) = rightTruncState S N (fastInputLog S) μ (x, v)) ∧
    (Φ.chart N M hN hM).beta μ x = leftTrunc S N (fastBeta S) μ x := by
  have hr : 0 < Φ.stateRadius := Φ.state_positive
  have hrS : 16 * Φ.stateRadius < S.stateRadius := Φ.state_inside
  have hp : 16 * Φ.parameterRadius < S.parameterRadius := Φ.parameter_inside
  have hu := fiberOne_chartInput_uniq h (Φ.chart N M hN hM) hr hrS hp hx hN
  have hxb := mixedFastChartDomain_subset_base S N M _ hx
  constructor
  · intro v hv
    by_cases hB : mixedChartRightCharge S μ < N
    · rw [rightTruncState_of_lt hB]
      have hdiffG : DifferentiableOn ℂ (fun z => (Φ.chart N M hN hM).inputLog μ (x, z))
          (Metric.ball 0 (4 * Φ.stateRadius)) :=
        (fiberOne_chartInput_analytic_fiber (Φ.chart N M hN hM) hx μ).differentiableOn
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
        have hCI := fiberOne_chartInput_chart_coeff h (Φ.chart N M hN hM) hr hrS hp hx hBr 0
        have hUI := fiberOne_chartInput_universal_coeff h μ x hxb hBr 0
        have hpr := fiberOne_chartInput_cf_mul_deriv_congr x.2.2 μ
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


/-- The Taylor coefficients at zero of the chart input logarithm are the universal input coefficients. This is the
Taylor step of the input universality statement (`mixedFastChart_input_eq_trunc`), stated separately. -/
private theorem fiberOne_chart_input_taylor (h : S.damped = true) (Φ : MixedFastChartLibrary S)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) (κ : MixedFastIndex S)
    (hκ : mixedChartRightCharge S κ < N) (j : ℕ) :
    iteratedDeriv j (fun v => (Φ.chart N M hN hM).inputLog κ (x, v)) 0 / (j.factorial : ℂ) =
      fastInputCoeff S x.1 x.2.2 κ j := by
  have hu := fiberOne_chartInput_uniq h (Φ.chart N M hN hM) Φ.state_positive Φ.state_inside
    Φ.parameter_inside hx hN (additiveFastDegree κ) κ rfl hκ j
  simpa [taylorSeries, inputSer, PowerSeries.coeff_mk, cf_ser] using hu

private theorem fiberOne_fastInputCoeff_zero_local (S : MixedSpec) (c : ℂ)
    (η : ComplexSpace S.ordinaryDimension) (m : ℕ) :
    fastInputCoeff S c η 0 m = 0 := by
  simp [fastInputCoeff, triangularFix, Function.iterate_succ_apply', fastInputStep]

private theorem fiberOne_jointFront_append_local (S : MixedSpec) (μ : MixedFastIndex S) (m : ℕ) :
    jointFront S (Fin.append μ (fun _ : Fin 1 => m)) = μ := by
  funext i
  simp [jointFront, Fin.append_left]

private theorem fiberOne_jointFront_zero_local (S : MixedSpec) :
    jointFront S (0 : Fin (S.left.count + S.right.count + 1) → ℕ) = 0 := by
  funext i
  rfl

private theorem fiberOne_jointLast_append_local (S : MixedSpec) (μ : MixedFastIndex S) (m : ℕ) :
    jointLast S (Fin.append μ (fun _ : Fin 1 => m)) = m := by
  unfold jointLast
  rw [show Fin.last (S.left.count + S.right.count) =
    Fin.natAdd (S.left.count + S.right.count) (0 : Fin 1) from rfl, Fin.append_right]

private theorem fiberOne_ser_cf_local {n : ℕ} (s : FastSeries n) : ser (fun μ => cf s μ) = s := by
  ext d
  simp [cf, ser, MvPowerSeries.coeff_apply]

private theorem fiberOne_cf_pow_congr_local {n : ℕ} {φ ψ : FastSeries n} {κ : Fin n → ℕ}
    (h : ∀ ν, ν ≤ κ → cf φ ν = cf ψ ν) (m : ℕ) :
    cf (φ ^ m) κ = cf (ψ ^ m) κ := by
  induction m generalizing κ with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, pow_succ]
      calc
        cf (φ ^ m * φ) κ =
            mixedCoefficientProduct (fun ν => cf (φ ^ m) ν) (fun ν => cf φ ν) κ := by
              rw [← fiberOne_ser_cf_local (φ ^ m), ← fiberOne_ser_cf_local φ]
              exact (mixedCoefficientProduct_eq_cf _ _ κ).symm
        _ = mixedCoefficientProduct (fun ν => cf (ψ ^ m) ν) (fun ν => cf ψ ν) κ :=
              mixedCoefficientProduct_congr (fun ν hν => ih (fun μ hμ =>
                h μ (le_trans hμ hν))) h
        _ = cf (ψ ^ m * ψ) κ := by
              rw [← fiberOne_ser_cf_local (ψ ^ m), ← fiberOne_ser_cf_local ψ]
              exact mixedCoefficientProduct_eq_cf _ _ κ

private theorem fiberOne_cf_scomp_congr_local {n : ℕ} (c : ℕ → ℂ) {φ ψ : FastSeries n}
    (hφ0 : MvPowerSeries.constantCoeff φ = 0)
    (hψ0 : MvPowerSeries.constantCoeff ψ = 0) {κ : Fin n → ℕ}
    (h : ∀ ν, ν ≤ κ → cf φ ν = cf ψ ν) : cf (scomp c φ) κ = cf (scomp c ψ) κ := by
  let d := Finsupp.equivFunOnFinite.symm κ
  have hd : (⇑d : Fin n → ℕ) = κ := by
    funext i
    simp [d]
  have hD : additiveFastDegree (⇑d) ≤ additiveFastDegree κ := by rw [hd]
  let f : StateSeries n := PowerSeries.mk fun m => MvPowerSeries.C (c m)
  change MvPowerSeries.coeff d (vcomp f φ) = MvPowerSeries.coeff d (vcomp f ψ)
  calc
    MvPowerSeries.coeff d (vcomp f φ) =
        ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m) :=
      coeff_vcomp_of_le hφ0 (D := additiveFastDegree κ) hD
    _ = ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          MvPowerSeries.coeff d (PowerSeries.coeff m f * ψ ^ m) := by
      apply Finset.sum_congr rfl
      intro m hm
      simp only [f, PowerSeries.coeff_mk, MvPowerSeries.coeff_C_mul]
      simpa [cf] using congrArg (fun z : ℂ => c m * z) (fiberOne_cf_pow_congr_local h m)
    _ = MvPowerSeries.coeff d (vcomp f ψ) :=
      (coeff_vcomp_of_le hψ0 (D := additiveFastDegree κ) hD).symm

private theorem fiberOne_cf_pow_eq_zero_of_degree_lt {n : ℕ} {φ : FastSeries n}
    (hφ : MvPowerSeries.constantCoeff φ = 0) {κ : Fin n → ℕ} {m : ℕ}
    (hdeg : additiveFastDegree κ < m) : cf (φ ^ m) κ = 0 := by
  let d := Finsupp.equivFunOnFinite.symm κ
  have hdegree : Finsupp.degree (R := ℕ) d = additiveFastDegree κ := by
    simp [d, Finsupp.degree_eq_weight_one, Finsupp.weight_eq_sum, additiveFastDegree]
  have hmorder : (m : ℕ∞) ≤ (φ ^ m).order :=
    MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero m hφ
  have hlt : ((Finsupp.degree (R := ℕ) d : ℕ) : ℕ∞) < (φ ^ m).order := by
    rw [hdegree]
    have hdeg' : ((additiveFastDegree κ : ℕ) : ℕ∞) < (m : ℕ∞) := by
      exact_mod_cast hdeg
    exact hdeg'.trans_le hmorder
  simpa [cf, d] using (MvPowerSeries.coeff_of_lt_order hlt)

private theorem fiberOne_cf_toState_coeff {n : ℕ} (s : FastSeries (n + 1))
    (κ : Fin n → ℕ) (j : ℕ) :
    cf (PowerSeries.coeff j (toState s)) κ =
      cf s (Fin.append κ (fun _ : Fin 1 => j)) := by
  simp only [toState, jser, PowerSeries.coeff_mk]
  exact cf_ser _ _

private theorem fiberOne_equivFunOnFinite_zero_local {n : ℕ} :
    Finsupp.equivFunOnFinite (0 : Fin n →₀ ℕ) = 0 := by
  funext i
  simp

private theorem fiberOne_equivFunOnFinite_symm_zero_local {n : ℕ} :
    Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
  apply Finsupp.equivFunOnFinite.injective
  simp [fiberOne_equivFunOnFinite_zero_local]

private theorem fiberOne_cf_one_local {n : ℕ} (μ : Fin n → ℕ) :
    cf (1 : FastSeries n) μ = if μ = 0 then 1 else 0 := by
  classical
  by_cases hμ : μ = 0
  · subst μ
    unfold cf
    rw [fiberOne_equivFunOnFinite_symm_zero_local, MvPowerSeries.coeff_one]
    simp
  · have hcoe : Finsupp.equivFunOnFinite.symm μ ≠ 0 := by
      intro he
      have hh := congrArg Finsupp.equivFunOnFinite he
      apply hμ
      simpa [fiberOne_equivFunOnFinite_zero_local] using hh
    simp [cf, MvPowerSeries.coeff_one, hμ, hcoe]

private theorem fiberOne_cf_C_local {n : ℕ} (a : ℂ) (μ : Fin n → ℕ) :
    cf (MvPowerSeries.C a : FastSeries n) μ = if μ = 0 then a else 0 := by
  classical
  by_cases hμ : μ = 0
  · subst μ
    unfold cf
    rw [fiberOne_equivFunOnFinite_symm_zero_local, MvPowerSeries.coeff_C]
    simp
  · have hcoe : Finsupp.equivFunOnFinite.symm μ ≠ 0 := by
      intro he
      have hh := congrArg Finsupp.equivFunOnFinite he
      apply hμ
      simpa [fiberOne_equivFunOnFinite_zero_local] using hh
    simp [cf, MvPowerSeries.coeff_C, hμ, hcoe]

private theorem fiberOne_cf_zero_local {n : ℕ} (μ : Fin n → ℕ) :
    cf (0 : FastSeries n) μ = 0 := by
  simp [cf]

private theorem fiberOne_one_apply_local {n : ℕ} (d : Fin n →₀ ℕ) :
    (1 : FastSeries n) d = if d = 0 then 1 else 0 := by
  classical
  change MvPowerSeries.coeff d (1 : MvPowerSeries (Fin n) ℂ) = _
  rw [MvPowerSeries.coeff_one]

private theorem fiberOne_append_one_eq_zero_iff {n : ℕ} (μ : Fin n → ℕ) (j : ℕ) :
    Fin.append μ (fun _ : Fin 1 => j) = 0 ↔ μ = 0 ∧ j = 0 := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrFun h (Fin.castAdd 1 i)
      simpa [Fin.append_left] using hi
    · have hj := congrFun h (Fin.last n)
      rw [show Fin.last n = Fin.natAdd n (0 : Fin 1) from rfl, Fin.append_right] at hj
      exact hj
  · rintro ⟨rfl, rfl⟩
    funext i
    exact Fin.addCases (fun i => by simp [Fin.append_left])
      (fun i => by simp [Fin.append_right]) i

private theorem fiberOne_toState_one {n : ℕ} :
    toState (1 : FastSeries (n + 1)) = 1 := by
  ext j d
  have hcf (s : FastSeries n) :
      cf s (Finsupp.equivFunOnFinite d) = MvPowerSeries.coeff d s := by
    simp [cf]
  rw [← hcf (PowerSeries.coeff j (toState (1 : FastSeries (n + 1)))),
    ← hcf (PowerSeries.coeff j (1 : StateSeries n))]
  rw [fiberOne_cf_toState_coeff]
  rw [PowerSeries.coeff_one]
  by_cases hj : j = 0
  · subst j
    simp [fiberOne_cf_one_local, fiberOne_append_one_eq_zero_iff]
  · simp [fiberOne_cf_one_local, fiberOne_append_one_eq_zero_iff, hj, fiberOne_cf_zero_local]

private theorem fiberOne_toState_pow {n : ℕ} (s : FastSeries (n + 1)) (m : ℕ) :
    toState (s ^ m) = (toState s) ^ m := by
  induction m with
  | zero => simpa using (fiberOne_toState_one (n := n))
  | succ m ih => rw [pow_succ, toState_mul, ih, pow_succ]

private theorem fiberOne_toState_C {n : ℕ} (a : ℂ) :
    toState (MvPowerSeries.C a : FastSeries (n + 1)) =
      PowerSeries.C (MvPowerSeries.C a : FastSeries n) := by
  ext j d
  have hcf (s : FastSeries n) :
      cf s (Finsupp.equivFunOnFinite d) = MvPowerSeries.coeff d s := by
    simp [cf]
  rw [← hcf (PowerSeries.coeff j (toState (MvPowerSeries.C a : FastSeries (n + 1)))),
    ← hcf (PowerSeries.coeff j (PowerSeries.C (MvPowerSeries.C a : FastSeries n)))]
  rw [fiberOne_cf_toState_coeff]
  rw [PowerSeries.coeff_C]
  by_cases hj : j = 0
  · subst j
    simp [fiberOne_cf_C_local, fiberOne_append_one_eq_zero_iff]
  · simp [fiberOne_cf_C_local, fiberOne_append_one_eq_zero_iff, hj, fiberOne_cf_zero_local]

private theorem fiberOne_coeff_joint_C_pow_state {n : ℕ} (a : ℂ)
    (s : FastSeries (n + 1)) (m : ℕ) (κ : Fin n → ℕ) (j : ℕ) :
    MvPowerSeries.coeff
        (Finsupp.equivFunOnFinite.symm (Fin.append κ (fun _ : Fin 1 => j)))
        (MvPowerSeries.C a * s ^ m) =
      a * cf (PowerSeries.coeff j ((toState s) ^ m)) κ := by
  calc
    MvPowerSeries.coeff
        (Finsupp.equivFunOnFinite.symm (Fin.append κ (fun _ : Fin 1 => j)))
        (MvPowerSeries.C a * s ^ m) =
      cf (MvPowerSeries.C a * s ^ m) (Fin.append κ (fun _ : Fin 1 => j)) := rfl
    _ = cf (PowerSeries.coeff j (toState (MvPowerSeries.C a * s ^ m))) κ :=
      (fiberOne_cf_toState_coeff _ _ _).symm
    _ = a * cf (PowerSeries.coeff j ((toState s) ^ m)) κ := by
      rw [toState_mul, fiberOne_toState_C, fiberOne_toState_pow, PowerSeries.coeff_C_mul]
      simp [cf, MvPowerSeries.coeff_C_mul]

/- Proof sketch. Fix `κ` with `B κ < N` and zero the input logarithm above `κ`
(`mixedCoefficientAnalytic_congr`, pointwise in `v`; rows `ν ≤ κ` have `B ν < N`). Each
`v ↦ fastInputLog S ν (x, v)` is analytic at `0` with Taylor coefficients
`fastInputCoeff S x.1 x.2.2 ν m` (it is a power series converging on `‖v‖ < 8 r` by
`R.input_coeff_bound`: `HasFPowerSeriesOnBall` of `FormalMultilinearSeries.ofScalars`, or
`fastInputLog_analytic` plus uniqueness of power series coefficients), so
`taylorSeries (fun ν v => fastInputLog S ν (x, v)) = toState (ser (jointInputArray S x))` on the
relevant rows. By `mixedCoefficientAnalytic_eq_cf` the unit is
`∑_{k ≤ |κ|} cf ((ser b)^k) κ / k!` with `b ν = fastInputLog S ν (x, v)` (constant coefficient
`fastInputLog S 0 (x, v) = 0`, so `exp` derivatives at `0` are `1`); iterate
`taylorSeries_product` on the powers and use `toState_mul` and `coeff_vcomp_of_le` on the joint
side to identify `toState (scomp expCoeff (ser (jointInputArray S x)))`. -/
/-- Below the input cutoff the state Taylor coefficients of the input unit are the
coefficients of `exp H₁` in the joint ring. -/

private theorem fiberOne_inputUnit_taylor (S : MixedSpec) (h : S.damped = true) {N : ℕ}
    (r : ℝ) (hr : 0 < r) (x : MixedChartParameter S)
    (hAn : ∀ μ : MixedFastIndex S, mixedChartRightCharge S μ < N →
      AnalyticOnNhd ℂ (fun v => fastInputLog S μ (x, v)) (Metric.ball 0 r))
    (hT : ∀ μ : MixedFastIndex S, mixedChartRightCharge S μ < N → ∀ j : ℕ,
      iteratedDeriv j (fun v => fastInputLog S μ (x, v)) 0 / (j.factorial : ℂ) =
        fastInputCoeff S x.1 x.2.2 μ j)
    (κ : MixedFastIndex S) (hB : mixedChartRightCharge S κ < N) (j : ℕ) :
    iteratedDeriv j (fun v => mixedInputUnit (fastInputLog S) x v κ) 0 / (j.factorial : ℂ) =
      cf (PowerSeries.coeff j (inputUnitSer S x)) κ := by
  let U : Set ℂ := Metric.ball 0 r
  let A : MixedFastIndex S → ℂ → ℂ := fun μ v =>
    if μ ≤ κ then fastInputLog S μ (x, v) else 0
  let jointA : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℂ := fun ξ =>
    if jointFront S ξ ≤ κ then
      fastInputCoeff S x.1 x.2.2 (jointFront S ξ) (jointLast S ξ) else 0
  let Pwr : ℕ → MixedFastIndex S → ℂ → ℂ := fun m μ v =>
    cf ((ser (fun ν => A ν v)) ^ m) μ
  let Jtr : FastSeries (S.left.count + S.right.count + 1) := ser jointA
  let J : FastSeries (S.left.count + S.right.count + 1) := ser (jointInputArray S x)
  have hzero (v : ℂ) : A 0 v = 0 := by
    simp [A, fastInputLog, fiberOne_fastInputCoeff_zero_local]
  have hfastZero (v : ℂ) :
      MvPowerSeries.constantCoeff (ser (fun ν => A ν v)) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change A 0 v = 0
    exact hzero v
  have hJzero : MvPowerSeries.constantCoeff Jtr = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change jointA (Finsupp.equivFunOnFinite
      (0 : Fin (S.left.count + S.right.count + 1) →₀ ℕ)) = 0
    rw [fiberOne_equivFunOnFinite_zero_local]
    simp [jointA, fiberOne_jointFront_zero_local, jointLast, fiberOne_fastInputCoeff_zero_local]
  have hAOn : ∀ μ, AnalyticOnNhd ℂ (A μ) U := by
    intro μ
    by_cases hμ : μ ≤ κ
    · intro v hv
      have hBμ : mixedChartRightCharge S μ < N :=
        lt_of_le_of_lt (mixedChartCharge_mono S h hμ).2 hB
      simpa [A, hμ] using hAn μ hBμ v hv
    · intro v hv
      simpa [A, hμ] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) v)
  have hUzero : (0 : ℂ) ∈ U := by
    simp [U, hr]
  have hAanalytic (μ : MixedFastIndex S) : AnalyticAt ℂ (A μ) 0 := hAOn μ 0 hUzero
  have hTaylorA : taylorSeries A = toState Jtr := by
    ext m d
    let μ : MixedFastIndex S := Finsupp.equivFunOnFinite d
    simp only [taylorSeries, PowerSeries.coeff_mk, toState, jser, cf, ser,
      MvPowerSeries.coeff_apply]
    change iteratedDeriv m (A μ) 0 / (m.factorial : ℂ) =
      jointA (Fin.append μ (fun _ : Fin 1 => m))
    by_cases hμ : μ ≤ κ
    · have hBμ : mixedChartRightCharge S μ < N :=
        lt_of_le_of_lt (mixedChartCharge_mono S h hμ).2 hB
      have hcoeff := hT μ hBμ m
      simpa [A, jointA, hμ, fiberOne_jointFront_append_local, fiberOne_jointLast_append_local] using hcoeff
    · simp [A, jointA, hμ, fiberOne_jointFront_append_local]
  have hExpTaylor :
      (fun m => iteratedDeriv m Complex.exp 0 / (m.factorial : ℂ)) = expCoeff := by
    funext m
    simp [expCoeff, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]
  have hLogZero (v : ℂ) : fastInputLog S 0 (x, v) = 0 := by
    simpa [A] using hzero v
  have hLogSeriesZero (v : ℂ) :
      MvPowerSeries.constantCoeff (ser (fun μ => fastInputLog S μ (x, v))) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change fastInputLog S 0 (x, v) = 0
    exact hLogZero v
  have hLogAgree (v : ℂ) : ∀ μ, μ ≤ κ →
      cf (ser (fun ν => fastInputLog S ν (x, v))) μ =
        cf (ser (fun ν => A ν v)) μ := by
    intro μ hμ
    rw [cf_ser, cf_ser]
    simp [A, hμ]
  have hUnitEq (v : ℂ) :
      mixedInputUnit (fastInputLog S) x v κ =
        cf (scomp expCoeff (ser (fun μ => A μ v))) κ := by
    unfold mixedInputUnit
    calc
      mixedCoefficientAnalytic Complex.exp (fun μ => fastInputLog S μ (x, v)) κ =
          cf (scomp expCoeff
            (ser (fun μ => fastInputLog S μ (x, v)) - MvPowerSeries.C 0)) κ := by
            rw [mixedCoefficientAnalytic_eq_cf, hLogZero v, hExpTaylor]
      _ = cf (scomp expCoeff (ser (fun μ => fastInputLog S μ (x, v)))) κ := by simp
      _ = cf (scomp expCoeff (ser (fun μ => A μ v))) κ :=
            fiberOne_cf_scomp_congr_local expCoeff (hLogSeriesZero v) (hfastZero v) (hLogAgree v)
  have hPowSucc (m : ℕ) (μ : MixedFastIndex S) (v : ℂ) :
      Pwr (m + 1) μ v =
        mixedCoefficientProduct (fun ν => Pwr m ν v) (fun ν => A ν v) μ := by
    let ψ := ser (fun ν => A ν v)
    have hser : ser (fun ν => cf (ψ ^ m) ν) = ψ ^ m := by
      ext d
      simp [cf, ser, MvPowerSeries.coeff_apply]
    change cf (ψ ^ (m + 1)) μ = _
    rw [pow_succ, ← hser]
    exact (mixedCoefficientProduct_eq_cf _ _ μ).symm
  have hPowOn : ∀ m μ, AnalyticOnNhd ℂ (Pwr m μ) U := by
    intro m
    induction m with
    | zero =>
        intro μ
        exact analyticOnNhd_const
    | succ m ih =>
        intro μ
        have heq : Pwr (m + 1) μ =
            fun v => mixedCoefficientProduct (fun ν => Pwr m ν v) (fun ν => A ν v) μ := by
          funext v
          exact hPowSucc m μ v
        rw [heq]
        apply analyticOnNhd_mixedCoefficientProduct
        · intro ν hν
          exact ih ν
        · intro ν hν
          exact hAOn ν
  have hPowTaylor : ∀ m, taylorSeries (Pwr m) = (taylorSeries A) ^ m := by
    intro m
    induction m with
    | zero =>
        ext q d
        by_cases hq : q = 0
        · subst q
          have hindex : Finsupp.equivFunOnFinite d = 0 ↔ d = 0 := by
            constructor
            · intro hd
              apply Finsupp.equivFunOnFinite.injective
              simpa [fiberOne_equivFunOnFinite_zero_local] using hd
            · intro hd
              subst d
              exact fiberOne_equivFunOnFinite_zero_local
          simp [Pwr, taylorSeries, fiberOne_cf_one_local, PowerSeries.coeff_one,
            MvPowerSeries.coeff_one, MvPowerSeries.coeff_apply, ser, hindex]
          rw [fiberOne_one_apply_local]
        · simp [Pwr, taylorSeries, hq, iteratedDeriv_const, PowerSeries.coeff_one,
            MvPowerSeries.coeff_apply, ser]
          change (0 : ℂ) = 0
          rfl
    | succ m ih =>
        have heq : Pwr (m + 1) =
            fun μ v => mixedCoefficientProduct (fun ν => Pwr m ν v) (fun ν => A ν v) μ := by
          funext μ v
          exact hPowSucc m μ v
        rw [heq, taylorSeries_product]
        · rw [ih, pow_succ]
        · intro μ
          exact hPowOn m μ 0 hUzero
        · intro μ
          exact hAOn μ 0 hUzero
  have hUnitPoly (v : ℂ) :
      mixedInputUnit (fastInputLog S) x v κ =
        ∑ m ∈ Finset.range (additiveFastDegree κ + 1), expCoeff m * Pwr m κ v := by
    rw [hUnitEq v]
    change MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm κ)
      (vcomp (PowerSeries.mk fun m => MvPowerSeries.C (expCoeff m))
        (ser (fun μ => A μ v))) = _
    rw [coeff_vcomp_of_le (hφ := hfastZero v)
      (D := additiveFastDegree κ) (hD := by
        have hd : (⇑(Finsupp.equivFunOnFinite.symm κ) : MixedFastIndex S) = κ := by
          funext i
          simp
        rw [hd])]
    simp [Pwr, PowerSeries.coeff_mk, MvPowerSeries.coeff_C_mul, cf]
  have hUnitFun :
      (fun v => mixedInputUnit (fastInputLog S) x v κ) =
        fun v => ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          expCoeff m * Pwr m κ v := by
    funext v
    exact hUnitPoly v
  have hUnitTaylor :
      iteratedDeriv j (fun v => mixedInputUnit (fastInputLog S) x v κ) 0 /
          (j.factorial : ℂ) =
        ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          expCoeff m * (iteratedDeriv j (Pwr m κ) 0 / (j.factorial : ℂ)) := by
    rw [hUnitFun, iteratedDeriv_fun_sum]
    · simp_rw [iteratedDeriv_const_mul_field]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro m hm
      ring
    · intro m hm
      have han : AnalyticAt ℂ (Pwr m κ) 0 := hPowOn m κ 0 hUzero
      have hcont : ContDiffAt ℂ j (Pwr m κ) 0 := AnalyticAt.contDiffAt han
      have hconst : ContDiffAt ℂ j (fun _ : ℂ => expCoeff m) 0 := by fun_prop
      simpa using hconst.mul hcont
  have hPowCoeff (m : ℕ) :
      iteratedDeriv j (Pwr m κ) 0 / (j.factorial : ℂ) =
        cf (PowerSeries.coeff j ((taylorSeries A) ^ m)) κ := by
    calc
      iteratedDeriv j (Pwr m κ) 0 / (j.factorial : ℂ) =
          cf (PowerSeries.coeff j (taylorSeries (Pwr m))) κ := by
            simp [taylorSeries, PowerSeries.coeff_mk, cf_ser]
      _ = cf (PowerSeries.coeff j ((taylorSeries A) ^ m)) κ := by rw [hPowTaylor m]
  let ξ := Fin.append κ (fun _ : Fin 1 => j)
  let d := Finsupp.equivFunOnFinite.symm ξ
  have hdegree : additiveFastDegree ξ = additiveFastDegree κ + j := by
    simp [ξ, additiveFastDegree, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have hd : (⇑d : Fin (S.left.count + S.right.count + 1) → ℕ) = ξ := by
    funext i
    simp [d]
  have hD : additiveFastDegree (⇑d) ≤ additiveFastDegree κ + j := by
    rw [hd]
    exact hdegree.le
  have hRhsExpand :
      cf (PowerSeries.coeff j (toState (scomp expCoeff Jtr))) κ =
        ∑ m ∈ Finset.range (additiveFastDegree κ + j + 1),
          expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ := by
    rw [fiberOne_cf_toState_coeff]
    change MvPowerSeries.coeff d
      (vcomp (PowerSeries.mk fun m => MvPowerSeries.C (expCoeff m)) Jtr) = _
    rw [coeff_vcomp_of_le (hφ := hJzero) (D := additiveFastDegree κ + j) (hD := hD)]
    simp only [PowerSeries.coeff_mk]
    apply Finset.sum_congr rfl
    intro m hm
    simpa [d, ξ] using fiberOne_coeff_joint_C_pow_state (expCoeff m) Jtr m κ j
  have hPowZero (m : ℕ) (hm : additiveFastDegree κ < m) : Pwr m κ = 0 := by
    funext v
    exact fiberOne_cf_pow_eq_zero_of_degree_lt (hfastZero v) hm
  have hCoeffZero (m : ℕ) (hm : additiveFastDegree κ < m) :
      cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ = 0 := by
    rw [← hTaylorA, ← hPowTaylor m]
    simp only [taylorSeries, PowerSeries.coeff_mk, cf_ser]
    change iteratedDeriv j (Pwr m κ) 0 / (j.factorial : ℂ) = 0
    rw [hPowZero m hm]
    simp
  have hTrim :
      (∑ m ∈ Finset.range (additiveFastDegree κ + j + 1),
          expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ) =
        ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ := by
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun m => expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ)
      (show additiveFastDegree κ + 1 ≤ additiveFastDegree κ + j + 1 by omega)
    have hIco :
        (∑ m ∈ Finset.Ico (additiveFastDegree κ + 1) (additiveFastDegree κ + j + 1),
          expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have hmκ : additiveFastDegree κ < m :=
        Nat.lt_of_succ_le (Finset.mem_Ico.mp hm).1
      simp [hCoeffZero m hmκ]
    calc
      _ =
        (∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ) +
          (∑ m ∈ Finset.Ico (additiveFastDegree κ + 1) (additiveFastDegree κ + j + 1),
            expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ) := hsplit.symm
      _ = _ := by rw [hIco, add_zero]
  have hJzeroFull : MvPowerSeries.constantCoeff J = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change jointInputArray S x (Finsupp.equivFunOnFinite
      (0 : Fin (S.left.count + S.right.count + 1) →₀ ℕ)) = 0
    rw [fiberOne_equivFunOnFinite_zero_local]
    simp [jointInputArray, fiberOne_jointFront_zero_local, jointLast, fiberOne_fastInputCoeff_zero_local]
  have hJagree (ξ' : Fin (S.left.count + S.right.count + 1) → ℕ)
      (hξ' : ξ' ≤ ξ) : cf J ξ' = cf Jtr ξ' := by
    rw [cf_ser, cf_ser]
    have hfront : jointFront S ξ' ≤ κ := by
      calc
        jointFront S ξ' ≤ jointFront S ξ := fun i => hξ' (Fin.castAdd 1 i)
        _ = κ := fiberOne_jointFront_append_local S κ j
    simp [J, Jtr, jointA, jointInputArray, hfront]
  have hActual :
      cf (PowerSeries.coeff j (inputUnitSer S x)) κ =
        cf (PowerSeries.coeff j (toState (scomp expCoeff Jtr))) κ := by
    rw [inputUnitSer, fiberOne_cf_toState_coeff, fiberOne_cf_toState_coeff]
    exact fiberOne_cf_scomp_congr_local expCoeff hJzeroFull hJzero (κ := ξ) hJagree
  calc
    iteratedDeriv j (fun v => mixedInputUnit (fastInputLog S) x v κ) 0 /
        (j.factorial : ℂ) =
        ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          expCoeff m * cf (PowerSeries.coeff j ((taylorSeries A) ^ m)) κ := by
            rw [hUnitTaylor]
            apply Finset.sum_congr rfl
            intro m hm
            rw [hPowCoeff]
    _ = ∑ m ∈ Finset.range (additiveFastDegree κ + 1),
          expCoeff m * cf (PowerSeries.coeff j ((toState Jtr) ^ m)) κ := by
            rw [hTaylorA]
    _ = cf (PowerSeries.coeff j (toState (scomp expCoeff Jtr))) κ := by
            rw [hRhsExpand, hTrim]
    _ = cf (PowerSeries.coeff j (inputUnitSer S x)) κ := hActual.symm

/-- The universal input unit along the graph agrees with the series substitution in
the joint ring. -/
private theorem fiberOne_inputGraph_agree (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) (x : MixedChartParameter S) (hx : x ∈ fastBaseDomain S N ρ)
    (r : ℝ) (hr : 0 < r)
    (hAn : ∀ μ : MixedFastIndex S, mixedChartRightCharge S μ < N →
      AnalyticOnNhd ℂ (fun v => fastInputLog S μ (x, v)) (Metric.ball 0 r))
    (hT : ∀ μ : MixedFastIndex S, mixedChartRightCharge S μ < N → ∀ j : ℕ,
      iteratedDeriv j (fun v => fastInputLog S μ (x, v)) 0 / (j.factorial : ℂ) =
        fastInputCoeff S x.1 x.2.2 μ j) :
    AgreeOn (leftSet S N ∩ rightSet S N) (ser (fastInputGraph S x))
      (vcomp (inputUnitSer S x) (graphSer S x)) := by
  obtain ⟨hO, hI⟩ := chargeSets_isLowerSet S h N
  intro μ hμ
  rw [cf_ser, fastInputGraph, mixedStateComposition_eq_cf S _ (φ := fun ν => fastGraph S ν x)
    (fastGraph_zero x)]
  refine AgreeOn.vcomp (hO.inter hI) (fun j => ?_) (AgreeOn.refl _ _) μ hμ
  intro κ hκ
  rw [taylorSeries, PowerSeries.coeff_mk, cf_ser]
  exact fiberOne_inputUnit_taylor S h r hr x hAn hT κ hκ.2 j

/-- The linear defect `Ψ(φ) t₁⁰` agrees with its series form in the joint ring. -/
private theorem fiberOne_linearDefect_agree (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) (x : MixedChartParameter S) (hx : x ∈ fastBaseDomain S N ρ)
    (r : ℝ) (hr : 0 < r)
    (hAn : ∀ μ : MixedFastIndex S, mixedChartRightCharge S μ < N →
      AnalyticOnNhd ℂ (fun v => fastInputLog S μ (x, v)) (Metric.ball 0 r))
    (hT : ∀ μ : MixedFastIndex S, mixedChartRightCharge S μ < N → ∀ j : ℕ,
      iteratedDeriv j (fun v => fastInputLog S μ (x, v)) 0 / (j.factorial : ℂ) =
        fastInputCoeff S x.1 x.2.2 μ j) :
    AgreeOn (leftSet S N ∩ rightSet S N) (ser (fastLinearDefect S x))
      (vcomp (inputUnitSer S x) (graphSer S x) * ser (fastLinearSeed S x)) := by
  obtain ⟨hO, hI⟩ := chargeSets_isLowerSet S h N
  intro μ hμ
  rw [cf_ser, fastLinearDefect, mixedCoefficientProduct_eq_cf]
  exact (AgreeOn.mul (hO.inter hI) (fiberOne_inputGraph_agree S h hρ x hx r hr hAn hT) (AgreeOn.refl _ _)) μ hμ

/-- `Δ (Ψ(φ) t₁⁰) = 0` in the joint ring. -/
private theorem fiberOne_wderiv_linearDefect (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) (x : MixedChartParameter S) (hx : x ∈ fastBaseDomain S N ρ)
    (r : ℝ) (hr : 0 < r)
    (hAn : ∀ μ : MixedFastIndex S, mixedChartRightCharge S μ < N →
      AnalyticOnNhd ℂ (fun v => fastInputLog S μ (x, v)) (Metric.ball 0 r))
    (hT : ∀ μ : MixedFastIndex S, mixedChartRightCharge S μ < N → ∀ j : ℕ,
      iteratedDeriv j (fun v => fastInputLog S μ (x, v)) 0 / (j.factorial : ℂ) =
        fastInputCoeff S x.1 x.2.2 μ j) :
    AgreeOn (leftSet S N ∩ rightSet S N)
      (wderiv (imbW S) (vcomp (inputUnitSer S x) (graphSer S x) * ser (fastLinearSeed S x))) 0 := by
  obtain ⟨hO, hI⟩ := chargeSets_isLowerSet S h N
  have hJ := hO.inter hI
  have hw : IsAddWeight (imbW S) := mixedChartImbalance_isAddWeight S
  have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hx.2.2.2 hρ
  have hb : ser (fastDerivComposition S x) =
      vcomp (PowerSeries.derivative (fieldSer S x.2.2)) (graphSer S x) :=
    ser_ext fun μ => by rw [cf_ser, fastDerivComposition_series S h x hη μ]
  have hchain := fastInput_chain S h x hx
  have hlog := (fastLinearLog_wderiv S h hρ x hx).mono (J := leftSet S N ∩ rightSet S N)
    Set.inter_subset_left
  rw [hb] at hlog
  rw [wderiv_mul hw, wderiv_inputUnit_vcomp, fastLinearSeed_ser,
    wderiv_expSeries hw (constantCoeff_linearLog S x)]
  have h1 := ((AgreeOn.refl _ (vcomp (inputUnitSer S x) (graphSer S x))).mul hJ hchain).mul hJ
    (AgreeOn.refl _ (scomp (fun j => 1 / (j.factorial : ℂ)) (ser (fastLinearLog S x))))
  have h2 := (AgreeOn.refl _ (vcomp (inputUnitSer S x) (graphSer S x) *
    scomp (fun j => 1 / (j.factorial : ℂ)) (ser (fastLinearLog S x)))).mul hJ hlog
  refine (AgreeOn.of_eq (by ring)).trans ((h1.add h2).trans (AgreeOn.of_eq ?_))
  ring


/-- The balanced normalization `Ψ(φ) t₁ = 1` in the joint ring.
Source: `08-mixed.tex:877–886`. -/
private theorem fiberOne_fastLinear_normalization (S : MixedSpec) (h : S.damped = true)
    {N : ℕ} {ρ : ℝ} (hρd : ρ ≤ S.parameterRadius) (μ : MixedFastIndex S) (x : MixedChartParameter S)
    (hx : x ∈ fastBaseDomain S N ρ) (r : ℝ) (hr : 0 < r)
    (hAn : ∀ κ : MixedFastIndex S, mixedChartRightCharge S κ < N →
      AnalyticOnNhd ℂ (fun v => fastInputLog S κ (x, v)) (Metric.ball 0 r))
    (hT : ∀ κ : MixedFastIndex S, mixedChartRightCharge S κ < N → ∀ j : ℕ,
      iteratedDeriv j (fun v => fastInputLog S κ (x, v)) 0 / (j.factorial : ℂ) =
        fastInputCoeff S x.1 x.2.2 κ j)
    (hA : mixedChartLeftCharge S μ < N) (hB : mixedChartRightCharge S μ < N) :
    mixedCoefficientProduct
      (fun ν => mixedStateComposition S
        (fun κ v => mixedInputUnit (rightTruncState S N (fastInputLog S)) x v κ)
        (fun κ => leftTrunc S N (fastGraph S) κ x) ν)
      (fun ν => leftTrunc S N (fastFiber S 1) ν x) μ = if μ = 0 then 1 else 0 := by
  obtain ⟨hO, hI⟩ := chargeSets_isLowerSet S h N
  have hJ := hO.inter hI
  have hw : IsAddWeight (imbW S) := mixedChartImbalance_isAddWeight S
  set J := leftSet S N ∩ rightSet S N with hJdef
  set d := ser (fastLinearDefect S x) with hd
  have hc : MvPowerSeries.constantCoeff d = fastLinearDefect S x 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hd]
    simp [ser, MvPowerSeries.coeff_apply]
  set V := scomp (fun j => iteratedDeriv j (fun z : ℂ => z⁻¹) (MvPowerSeries.constantCoeff d) /
    (j.factorial : ℂ)) (d - MvPowerSeries.C (MvPowerSeries.constantCoeff d)) with hV
  have hdV : d * V = 1 :=
    mul_scomp_inv (by rw [hc, fastLinearDefect_zero]; exact one_ne_zero)
  -- the defect is balanced in the joint ring
  have hdbal : AgreeOn J (wderiv (imbW S) d) 0 :=
    ((fiberOne_linearDefect_agree S h hρd x hx r hr hAn hT).wderiv (imbW S)).trans (fiberOne_wderiv_linearDefect S h hρd x hx r hr hAn hT)
  -- hence so is its reciprocal
  have hzero : wderiv (imbW S) d * V + d * wderiv (imbW S) V = 0 := by
    rw [← wderiv_mul hw, hdV, wderiv_one hw]
  have e1 : d * wderiv (imbW S) V = 0 - wderiv (imbW S) d * V := by
    linear_combination hzero
  have a1 : AgreeOn J (d * wderiv (imbW S) V) 0 := by
    rw [e1]
    refine ((AgreeOn.refl J 0).sub (hdbal.mul hJ (AgreeOn.refl J V))).trans
      (AgreeOn.of_eq ?_)
    ring
  have hVbal : AgreeOn J (wderiv (imbW S) V) 0 := by
    have a2 := (AgreeOn.refl J V).mul hJ a1
    refine (AgreeOn.of_eq ?_).trans (a2.trans (AgreeOn.of_eq (mul_zero V)))
    rw [← mul_assoc, mul_comm V d, hdV, one_mul]
  -- the balanced reciprocal is the reciprocal in the joint ring
  have hρ : AgreeOn J (ser (fastBalancedReciprocal S x)) V := by
    intro ν hν
    rw [cf_ser]
    by_cases hb : mixedChartImbalance S ν = 0
    · rw [fastBalancedReciprocal, if_pos hb, mixedCoefficientAnalytic_eq_cf, hV, hc]
    · rw [fastBalancedReciprocal, if_neg hb]
      have := hVbal ν hν
      rw [cf_wderiv, cf_zero] at this
      have hb' : imbW S ν ≠ 0 := by simpa [imbW] using hb
      exact ((mul_eq_zero.mp this).resolve_left hb').symm
  -- assemble
  rw [mixedCoefficientProduct_eq_cf]
  have hΨ : AgreeOn J (ser fun ν => mixedStateComposition S
      (fun κ v => mixedInputUnit (rightTruncState S N (fastInputLog S)) x v κ)
      (fun κ => leftTrunc S N (fastGraph S) κ x) ν)
      (vcomp (inputUnitSer S x) (graphSer S x)) := by
    intro ν hν
    rw [cf_ser, inputGraph_trunc S h x hν, ← cf_ser (fastInputGraph S x) ν]
    exact fiberOne_inputGraph_agree S h hρd x hx r hr hAn hT ν hν
  have ht : AgreeOn J (ser fun ν => leftTrunc S N (fastFiber S 1) ν x)
      (ser (fastLinearSeed S x) * V) := by
    have e : AgreeOn J (ser fun ν => leftTrunc S N (fastFiber S 1) ν x)
        (ser fun ν => fastFiberOne S ν x) := by
      intro ν hν
      rw [cf_ser, cf_ser, leftTrunc_of_lt hν.1, fastFiber_one]
    rw [fastFiberOne_ser] at e
    exact e.trans ((AgreeOn.refl J _).mul hJ hρ)
  have hfin := (hΨ.mul hJ ht).trans (AgreeOn.of_eq (mul_assoc _ _ _).symm) |>.trans
    (((fiberOne_linearDefect_agree S h hρd x hx r hr hAn hT).symm.mul hJ (AgreeOn.refl J V)).trans
      (AgreeOn.of_eq hdV))
  rw [hfin μ ⟨hA, hB⟩, cf_one]

/-- The balanced normalization of the universal linear fiber, stated with a radius `ρ ≤ S.parameterRadius`, an
analyticity hypothesis on a ball of radius `r`, and the Taylor coefficients of the universal input logarithm in
place of a room. Source: `08-mixed.tex:877–886,1391–1400`. -/
private theorem fiberOne_normalization_universal (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) (r : ℝ) (hr : 0 < r) (x : MixedChartParameter S)
    (hx : x ∈ fastBaseDomain S N ρ)
    (hAn : ∀ κ : MixedFastIndex S, mixedChartRightCharge S κ < N →
      AnalyticOnNhd ℂ (fun v => fastInputLog S κ (x, v)) (Metric.ball 0 r))
    (hT : ∀ κ : MixedFastIndex S, mixedChartRightCharge S κ < N → ∀ j : ℕ,
      iteratedDeriv j (fun v => fastInputLog S κ (x, v)) 0 / (j.factorial : ℂ) =
        fastInputCoeff S x.1 x.2.2 κ j)
    (μ : MixedFastIndex S) (hA : mixedChartLeftCharge S μ < N) (hB : mixedChartRightCharge S μ < N) :
    mixedCoefficientProduct
      (fun ν => mixedStateComposition S
        (fun κ v => mixedInputUnit (rightTruncState S N (fastInputLog S)) x v κ)
        (fun κ => leftTrunc S N (fastGraph S) κ x) ν)
      (fun ν => leftTrunc S N (fastFiber S 1) ν x) μ = if μ = 0 then 1 else 0 :=
  fiberOne_fastLinear_normalization S h hρ μ x hx r hr hAn hT hA hB

/-- On the chart domain of a cutoff pair, the linear output fiber of a fast chart library is the output-truncated
universal linear fiber. Source: `08-mixed.tex:815–822,877–886,1391–1400`. -/
theorem mixedFastChart_fiberOne_eq_leftTrunc (h : S.damped = true) (Φ : MixedFastChartLibrary S)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) (μ : MixedFastIndex S) :
    (Φ.chart N M hN hM).fiber 1 μ x = leftTrunc S N (fastFiber S 1) μ x := by
  have hxb : x ∈ fastBaseDomain S N (4 * Φ.parameterRadius) :=
    mixedFastChartDomain_subset_base S N M _ hx
  have hρS : 4 * Φ.parameterRadius ≤ S.parameterRadius := by
    have := Φ.parameter_inside
    have := Φ.parameter_positive
    linarith
  have hG : ∀ κ, (Φ.chart N M hN hM).graph κ x = leftTrunc S N (fastGraph S) κ x :=
    fun κ => fiberOne_graph_eq_leftTrunc h Φ hN hM x hx κ
  have hI : ∀ κ, ∀ v : ℂ, ‖v‖ < 4 * Φ.stateRadius →
      (Φ.chart N M hN hM).inputLog κ (x, v) = rightTruncState S N (fastInputLog S) κ (x, v) :=
    fun κ => (fiberOne_input_eq_trunc h Φ hN hM x hx κ).1
  have hB : ∀ κ, (Φ.chart N M hN hM).beta κ x = leftTrunc S N (fastBeta S) κ x :=
    fun κ => (fiberOne_input_eq_trunc h Φ hN hM x hx κ).2
  have hAn : ∀ κ : MixedFastIndex S, mixedChartRightCharge S κ < N →
      AnalyticOnNhd ℂ (fun v => fastInputLog S κ (x, v)) (Metric.ball 0 (4 * Φ.stateRadius)) := by
    intro κ hκ
    have hcomp := AnalyticOnNhd.curry_right ((Φ.chart N M hN hM).input_analytic κ) (x := x)
    refine (hcomp.mono ?_).congr Metric.isOpen_ball ?_
    · intro v hv
      exact ⟨hx, by simpa using hv⟩
    · intro v hv
      have hvn : ‖v‖ < 4 * Φ.stateRadius := by simpa using hv
      show (Φ.chart N M hN hM).inputLog κ (x, v) = fastInputLog S κ (x, v)
      rw [hI κ v hvn]
      simp [rightTruncState, hκ]
  suffices key : ∀ d : ℕ, ∀ κ : MixedFastIndex S, additiveFastDegree κ = d →
      (Φ.chart N M hN hM).fiber 1 κ x = leftTrunc S N (fastFiber S 1) κ x from key _ μ rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro κ hκ
  have ih' : ∀ q : MixedFastIndex S, q ≤ κ → q ≠ κ →
      (Φ.chart N M hN hM).fiber 1 q x = leftTrunc S N (fastFiber S 1) q x := by
    intro q hq hne
    have hlt := fiberOne_degree_lt hq hne
    exact ih (additiveFastDegree q) (by omega) q rfl
  by_cases hA : mixedChartLeftCharge S κ < N
  · by_cases hbal : mixedChartImbalance S κ = 0
    · -- Balanced index: the normalization determines the value.
      have hBR : mixedChartRightCharge S κ < N := by
        have hEq : mixedChartRightCharge S κ = mixedChartLeftCharge S κ := by
          unfold mixedChartImbalance at hbal
          linarith
        rw [hEq]
        exact hA
      have hΨ : ∀ ν : MixedFastIndex S, ν ≤ κ →
          mixedStateComposition S (fun κ' v => mixedInputUnit (Φ.chart N M hN hM).inputLog x v κ')
              (fun κ' => (Φ.chart N M hN hM).graph κ' x) ν =
            mixedStateComposition S (fun κ' v => mixedInputUnit (rightTruncState S N (fastInputLog S)) x v κ')
              (fun κ' => leftTrunc S N (fastGraph S) κ' x) ν := by
        intro ν _
        apply mixedStateComposition_congr S
        · intro κ' _ j
          have hEv : (fun v => mixedInputUnit (Φ.chart N M hN hM).inputLog x v κ') =ᶠ[nhds 0]
              (fun v => mixedInputUnit (rightTruncState S N (fastInputLog S)) x v κ') := by
            filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 4 * Φ.stateRadius by
              linarith [Φ.state_positive])] with v hv
            have hvn : ‖v‖ < 4 * Φ.stateRadius := by simpa using hv
            simp only [mixedInputUnit]
            congr 1
            funext ν'
            exact hI ν' v hvn
          rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
            (Filter.EventuallyEq.iteratedFDeriv ℂ hEv j).eq_of_nhds]
        · intro κ' _
          exact hG κ'
      have hΨ0 : mixedStateComposition S (fun κ' v => mixedInputUnit (Φ.chart N M hN hM).inputLog x v κ')
            (fun κ' => (Φ.chart N M hN hM).graph κ' x) 0 = 1 := by
        rw [fiberOne_stateComposition_zero]
        exact fiberOne_inputUnit_zero S _ x 0 ((Φ.chart N M hN hM).input_zero x 0)
      have hnc := (Φ.chart N M hN hM).linear_normalization κ x hx hA hBR
      have hT : ∀ κ' : MixedFastIndex S, mixedChartRightCharge S κ' < N → ∀ j : ℕ,
          iteratedDeriv j (fun v => fastInputLog S κ' (x, v)) 0 / (j.factorial : ℂ) =
            fastInputCoeff S x.1 x.2.2 κ' j := by
        intro κ' hκ' j
        have hev : (fun v => fastInputLog S κ' (x, v)) =ᶠ[nhds 0]
            (fun v => (Φ.chart N M hN hM).inputLog κ' (x, v)) := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 4 * Φ.stateRadius by
            linarith [Φ.state_positive])] with v hv
          have hvn : ‖v‖ < 4 * Φ.stateRadius := by simpa using hv
          rw [hI κ' v hvn]
          simp [rightTruncState, hκ']
        have hder : iteratedDeriv j (fun v => fastInputLog S κ' (x, v)) 0 =
            iteratedDeriv j (fun v => (Φ.chart N M hN hM).inputLog κ' (x, v)) 0 := by
          rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
            (Filter.EventuallyEq.iteratedFDeriv ℂ hev j).eq_of_nhds]
        rw [hder, fiberOne_chart_input_taylor h Φ hN hM x hx κ' hκ' j]
      have hnu := fiberOne_normalization_universal h hρS (4 * Φ.stateRadius)
        (by linarith [Φ.state_positive]) x hxb hAn hT κ hA hBR
      have hkeyB := fiberOne_product_sub
        (fun ν => mixedStateComposition S (fun κ' v => mixedInputUnit (Φ.chart N M hN hM).inputLog x v κ')
          (fun κ' => (Φ.chart N M hN hM).graph κ' x) ν)
        (fun ν => (Φ.chart N M hN hM).fiber 1 ν x) (fun ν => leftTrunc S N (fastFiber S 1) ν x) κ
        (fun q hq hne => ih' q hq hne)
      have hPu := mixedCoefficientProduct_congr (a := fun ν => mixedStateComposition S
          (fun κ' v => mixedInputUnit (Φ.chart N M hN hM).inputLog x v κ')
          (fun κ' => (Φ.chart N M hN hM).graph κ' x) ν)
        (a' := fun ν => mixedStateComposition S
          (fun κ' v => mixedInputUnit (rightTruncState S N (fastInputLog S)) x v κ')
          (fun κ' => leftTrunc S N (fastGraph S) κ' x) ν)
        (b := fun ν => leftTrunc S N (fastFiber S 1) ν x) (b' := fun ν => leftTrunc S N (fastFiber S 1) ν x)
        (μ := κ) (fun ν hν => hΨ ν hν) (fun _ _ => rfl)
      beta_reduce at hkeyB hnc hnu hPu
      rw [hΨ0, one_mul] at hkeyB
      rw [hnc, hPu, hnu] at hkeyB
      have h2 : (Φ.chart N M hN hM).fiber 1 κ x - leftTrunc S N (fastFiber S 1) κ x = 0 := by
        rw [← hkeyB, sub_self]
      exact sub_eq_zero.mp h2
    · -- Unbalanced index: the linear equation determines the value.
      have hlinC := (Φ.chart N M hN hM).linear_equation κ x hx hA
      have hlinU := fastLinear_equation S h hρS κ x hxb hA
      simp only [hG, hB] at hlinC
      have hz : deriv (mixedChartField S x.2.2 0) 0 = 0 := by
        rw [← iteratedDeriv_one]
        exact mixedChartField_zero_row S h (lt_of_lt_of_le hxb.2.2.2 hρS) 1
      have hAzero : mixedStateComposition S (fun κ' v => deriv (mixedChartField S x.2.2 κ') v)
          (fun κ' => leftTrunc S N (fastGraph S) κ' x) 0 - leftTrunc S N (fastBeta S) 0 x = 0 := by
        rw [fiberOne_stateComposition_zero]
        simp [hz, leftTrunc, fastBeta]
      have hkey := fiberOne_product_sub
        (fun ν => mixedStateComposition S (fun κ' v => deriv (mixedChartField S x.2.2 κ') v)
          (fun κ' => leftTrunc S N (fastGraph S) κ' x) ν - leftTrunc S N (fastBeta S) ν x)
        (fun ν => (Φ.chart N M hN hM).fiber 1 ν x) (fun ν => leftTrunc S N (fastFiber S 1) ν x) κ
        (fun q hq hne => ih' q hq hne)
      beta_reduce at hkey
      have hmul : ((mixedChartImbalance S κ : ℚ) : ℂ) *
          ((Φ.chart N M hN hM).fiber 1 κ x - leftTrunc S N (fastFiber S 1) κ x) = 0 := by
        rw [mul_sub, hlinC, hlinU, hkey]
        simp only [hAzero, zero_mul]
      have himb : ((mixedChartImbalance S κ : ℚ) : ℂ) ≠ 0 := by
        exact_mod_cast hbal
      have h2 := (mul_eq_zero.mp hmul).resolve_left himb
      exact sub_eq_zero.mp h2
  · rw [(Φ.chart N M hN hM).fiber_support 1 κ x hA]
    unfold leftTrunc
    simp [hA]

end Hilbert16.MixedLayers
