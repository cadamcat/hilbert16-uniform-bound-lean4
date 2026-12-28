import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedLibrarySize
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastInverseSlopeDisk
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastRoomGap
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.FastBetaInverseSlopeGerm
import Hilbert16.MixedLayers.Pending.FastBetaLargeSlope
import Hilbert16.MixedLayers.Pending.FastDegreePolyGeometric
import Hilbert16.MixedLayers.Pending.FastFiberSubstitutionUniformGerm
import Hilbert16.MixedLayers.Pending.FastFiberSubstitutionUniformLargeSlope
import Hilbert16.MixedLayers.Pending.FastGraphInverseSlopeGerm
import Hilbert16.MixedLayers.Pending.FastGraphLargeSlope
import Hilbert16.MixedLayers.Pending.FastInputSubstitutionGerm
import Hilbert16.MixedLayers.Pending.FastInputSubstitutionLargeSlope
import Hilbert16.MixedLayers.Pending.ProductAnalytic
import Hilbert16.MixedLayers.Pending.ProductCongr
import Hilbert16.MixedLayers.Pending.ProductSeries
import Hilbert16.MixedLayers.Pending.SnormCoeff
import Hilbert16.MixedLayers.Pending.SnormMul
import Hilbert16.MixedLayers.Pending.SnormPow
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.Weighted.Pending.FastCoefficientPolyAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastCoefficientPowerCf
import Hilbert16.MixedLayers.Weighted.Pending.FastSnormPointwise
/-! # Disk data of the endpoint factors with a charge-independent radius constant

Each block of the endpoint factor (graph, balanced detuning, substituted output fiber, substituted input
coordinate) extends analytically in the inverse slope on disks of radius `c / (deg + 1)` and has, at the slopes
of such a disk, a weighted bound with weight `w = 4 a` on the indices of degree at most `deg`. The radius
constant of the output fibers does not depend on their order. Products and powers of the blocks are then
bounded through the weighted norm with the smaller weight `w' = 7 a / 2`, which makes the powers of the balanced
detuning geometric in the balanced degree and the majorants summable against `(3/2) (2 a) = 3 a < w'`.
Source: `08-mixed.tex:918–940,1009–1022,1073–1137`. -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology ENNReal NNReal

/-- Disk data of one block family: analytic continuation across zero inverse slope on the disk of radius
`c / (deg ν + 1)`, and at the inverse slopes of the disk of radius `c / (D + 1)` a bound `C` with weight `w`
on the indices of degree at most `D`. Source: `08-mixed.tex:1094–1118`. -/
def FastBlockDisk (S : MixedSpec) (c C w rv reta : ℝ)
    (f : MixedFastIndex S → ℂ → FastEndpointOrdinaryPoint S → ℂ) : Prop :=
  (∀ ν, ∃ g : ℂ × FastEndpointOrdinaryPoint S → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (c / ((additiveFastDegree ν : ℝ) + 1)) ×ˢ
        fastEndpointOrdinaryRoom S rv reta) ∧
      ∀ h y, h ∈ Metric.ball (0 : ℂ) (c / ((additiveFastDegree ν : ℝ) + 1)) → h ≠ 0 →
        y ∈ fastEndpointOrdinaryRoom S rv reta → g (h, y) = f ν h⁻¹ y) ∧
  ∀ (D : ℕ) (h : ℂ) y, h ∈ Metric.ball (0 : ℂ) (c / ((D : ℝ) + 1)) → h ≠ 0 →
    y ∈ fastEndpointOrdinaryRoom S rv reta →
      ∀ ν, additiveFastDegree ν ≤ D → ‖f ν h⁻¹ y‖ * w ^ additiveFastDegree ν ≤ C

theorem ball_div_succ_mono {c c' : ℝ} (hc' : 0 ≤ c') (hcc : c' ≤ c) {D E : ℕ} (hDE : D ≤ E) :
    Metric.ball (0 : ℂ) (c' / ((E : ℝ) + 1)) ⊆ Metric.ball (0 : ℂ) (c / ((D : ℝ) + 1)) := by
  apply Metric.ball_subset_ball
  have hD : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hE : (D : ℝ) + 1 ≤ (E : ℝ) + 1 := by
    have : (D : ℝ) ≤ (E : ℝ) := by exact_mod_cast hDE
    linarith
  calc c' / ((E : ℝ) + 1) ≤ c' / ((D : ℝ) + 1) := div_le_div_of_nonneg_left hc' hD hE
    _ ≤ c / ((D : ℝ) + 1) := div_le_div_of_nonneg_right hcc hD.le

theorem FastBlockDisk.mono {S : MixedSpec} {c c' C w rv reta : ℝ}
    {f : MixedFastIndex S → ℂ → FastEndpointOrdinaryPoint S → ℂ} (hc' : 0 ≤ c') (hcc : c' ≤ c)
    (hB : FastBlockDisk S c C w rv reta f) : FastBlockDisk S c' C w rv reta f := by
  refine ⟨fun ν => ?_, fun D h y hh h0 hy ν hν =>
    hB.2 D h y (ball_div_succ_mono hc' hcc le_rfl hh) h0 hy ν hν⟩
  obtain ⟨g, hg, hgeq⟩ := hB.1 ν
  exact ⟨g, hg.mono (Set.prod_mono (ball_div_succ_mono hc' hcc le_rfl) Set.Subset.rfl),
    fun h y hh h0 hy => hgeq h y (ball_div_succ_mono hc' hcc le_rfl hh) h0 hy⟩

theorem large_slope_of_mem_ball {K c : ℝ} (hK : 0 < K) (hc : 0 < c) (hcK : c * K ≤ 1) {D : ℕ} {h : ℂ}
    (hh : h ∈ Metric.ball (0 : ℂ) (c / ((D : ℝ) + 1))) (h0 : h ≠ 0) :
    K * ((D : ℝ) + 1) ≤ ‖h⁻¹‖ := by
  have hD1 : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hzpos : 0 < ‖h‖ := norm_pos_iff.mpr h0
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [norm_inv, le_inv_comm₀ (by positivity) hzpos]
  have h1 : c ≤ 1 / K := by rw [le_div_iff₀ hK]; exact hcK
  have h2 : (K * ((D : ℝ) + 1))⁻¹ = (1 / K) / ((D : ℝ) + 1) := by field_simp
  rw [h2]
  exact hh.le.trans (div_le_div_of_nonneg_right h1 hD1.le)

theorem slope_conditions {Λ B : ℝ} (hΛ : 0 ≤ Λ) (hB : 0 ≤ B) {D : ℕ} {s : ℝ}
    (hs : (2 * Λ + B) * ((D : ℝ) + 1) ≤ s) : 2 * Λ * D ≤ s ∧ B ≤ s := by
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  constructor <;> nlinarith

theorem fastBlockDisk_of {S : MixedSpec} {c C K w rv reta : ℝ} (hK : 0 < K) (hc : 0 < c) (hcK : c * K ≤ 1)
    {f : MixedFastIndex S → ℂ → FastEndpointOrdinaryPoint S → ℂ}
    (hgerm : ∀ ν, ∃ g : ℂ × FastEndpointOrdinaryPoint S → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (c / ((additiveFastDegree ν : ℝ) + 1)) ×ˢ
        fastEndpointOrdinaryRoom S rv reta) ∧
      ∀ h y, h ∈ Metric.ball (0 : ℂ) (c / ((additiveFastDegree ν : ℝ) + 1)) → h ≠ 0 →
        y ∈ fastEndpointOrdinaryRoom S rv reta → g (h, y) = f ν h⁻¹ y)
    (hbound : ∀ (D : ℕ) (s : ℂ) y, y ∈ fastEndpointOrdinaryRoom S rv reta → K * ((D : ℝ) + 1) ≤ ‖s‖ →
      ∀ ν, additiveFastDegree ν ≤ D → ‖f ν s y‖ * w ^ additiveFastDegree ν ≤ C) :
    FastBlockDisk S c C w rv reta f :=
  ⟨hgerm, fun D h y hh h0 hy ν hν => hbound D h⁻¹ y hy (large_slope_of_mem_ball hK hc hcK hh h0) ν hν⟩

/-- Disk data of the output graph. Source: `08-mixed.tex:836–850,1084–1118`. -/
theorem fastGraph_blockDisk {S : MixedSpec} (h : S.damped = true) (G : MixedTreeCoefficients S)
    (Φ : MixedFastChartLibrary S) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ FastBlockDisk S c C (4 * (mixedDampedSize G Φ).amplitude)
      (2 * (mixedDampedSize G Φ).inputRadius) (2 * (mixedDampedSize G Φ).parameterRadius)
      (fun μ c y => fastGraph S μ (c, 0, y.2)) := by
  set Z := mixedDampedSize G Φ with hZ
  have ha := Z.amplitude_positive
  have hchartA := Z.chart_amplitude
  have hPhiA := Φ.amplitude_inside
  have hchartP := Z.chart_parameter
  have hPhiP := Φ.parameter_inside
  have hp := Z.parameter_positive
  have hPhip := Φ.parameter_positive
  have hBd := S.field.bound_positive
  have hRs := S.stateRadius_positive
  set Λ : ℝ := (fastImbalanceSize S : ℝ) with hΛdef
  have hΛ : 0 ≤ Λ := NNReal.coe_nonneg _
  set B : ℝ := 64 * S.field.bound * 2 ^ (S.left.count + S.right.count) / S.stateRadius with hBdef
  have hB0 : 0 < B := by positivity
  set K : ℝ := 2 * Λ + B with hKdef
  have hKpos : 0 < K := by positivity
  have hreta : 2 * Z.parameterRadius ≤ S.parameterRadius := by linarith
  have hw4 : 4 * (4 * Z.amplitude) ≤ S.profileRadius := by linarith
  refine ⟨1 / K, by positivity, S.stateRadius / 4, by positivity,
    fastBlockDisk_of hKpos (by positivity) (by rw [one_div, inv_mul_cancel₀ hKpos.ne']) ?_ ?_⟩
  · intro μ
    refine fastGraph_inverseSlope_germ S h hreta (by positivity) ?_ μ
    rw [div_eq_mul_inv, one_mul, mul_comm 2, mul_assoc, inv_mul_le_iff₀ hKpos, mul_one]
    linarith
  · intro D s y hy hs ν hν
    have hη : ‖y.2 - complexify S.parameterCenter‖ < S.parameterRadius := lt_of_lt_of_le hy.2 hreta
    obtain ⟨hDle, hbigle⟩ := slope_conditions hΛ hB0.le hs
    exact fastGraphCoeff_norm_le_of_large_slope S h hη (by positivity) hw4 hDle hbigle ν hν

/-- Disk data of the balanced detuning. Source: `08-mixed.tex:836–850,1084–1118`. -/
theorem fastBeta_blockDisk {S : MixedSpec} (h : S.damped = true) (G : MixedTreeCoefficients S)
    (Φ : MixedFastChartLibrary S) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ FastBlockDisk S c C (4 * (mixedDampedSize G Φ).amplitude)
      (2 * (mixedDampedSize G Φ).inputRadius) (2 * (mixedDampedSize G Φ).parameterRadius)
      (fun μ c y => fastBeta S μ (c, 0, y.2)) := by
  set Z := mixedDampedSize G Φ with hZ
  have ha := Z.amplitude_positive
  have hchartA := Z.chart_amplitude
  have hPhiA := Φ.amplitude_inside
  have hchartP := Z.chart_parameter
  have hPhiP := Φ.parameter_inside
  have hp := Z.parameter_positive
  have hPhip := Φ.parameter_positive
  have hBd := S.field.bound_positive
  have hRs := S.stateRadius_positive
  set Λ : ℝ := (fastImbalanceSize S : ℝ) with hΛdef
  have hΛ : 0 ≤ Λ := NNReal.coe_nonneg _
  set E : ℝ := 2 * S.field.bound * 2 ^ (S.left.count + S.right.count) * (2 / S.stateRadius + 1)
    with hEdef
  have hE : 0 < E := by positivity
  set L : ℝ := 32 * S.field.bound * 2 ^ (S.left.count + S.right.count) * (2 / S.stateRadius + 1) /
    S.stateRadius with hLdef
  have hL : 0 < L := by positivity
  set K : ℝ := 2 * Λ + L with hKdef
  have hKpos : 0 < K := by positivity
  have hreta : 2 * Z.parameterRadius ≤ S.parameterRadius := by linarith
  have hw4 : 4 * (4 * Z.amplitude) ≤ S.profileRadius := by linarith
  refine ⟨1 / K, by positivity, E, hE.le,
    fastBlockDisk_of hKpos (by positivity) (by rw [one_div, inv_mul_cancel₀ hKpos.ne']) ?_ ?_⟩
  · intro μ
    refine fastBeta_inverseSlope_germ S h hreta (by positivity) ?_ μ
    rw [div_eq_mul_inv, one_mul, mul_comm 2, mul_assoc, inv_mul_le_iff₀ hKpos, mul_one]
    linarith
  · intro D s y hy hs ν hν
    have hη : ‖y.2 - complexify S.parameterCenter‖ < S.parameterRadius := lt_of_lt_of_le hy.2 hreta
    obtain ⟨hDle, hbigle⟩ := slope_conditions hΛ hL.le hs
    exact fastBeta_norm_le_of_large_slope S h hη (by positivity) hw4 hDle hbigle ν hν

/-- Disk data of the input coordinate with the balanced detuning substituted.
Source: `08-mixed.tex:836–850,938–940,1084–1118`. -/
theorem fastInput_blockDisk {S : MixedSpec} (h : S.damped = true) (G : MixedTreeCoefficients S)
    (Φ : MixedFastChartLibrary S) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ FastBlockDisk S c C (4 * (mixedDampedSize G Φ).amplitude)
      (2 * (mixedDampedSize G Φ).inputRadius) (2 * (mixedDampedSize G Φ).parameterRadius)
      (fun μ c y => mixedInputDetuningSubstitution S (fastInputLog S) (fastConstant S) (fastBeta S)
        (c, 0, y.2) y.1 μ) := by
  set Z := mixedDampedSize G Φ with hZ
  have ha := Z.amplitude_positive
  have hchartA := Z.chart_amplitude
  have hPhiA := Φ.amplitude_inside
  have hchartP := Z.chart_parameter
  have hPhiP := Φ.parameter_inside
  have hp := Z.parameter_positive
  have hPhip := Φ.parameter_positive
  have hchartI := Z.chart_input
  have hPhiI := Φ.state_inside
  have hi := Z.input_positive
  have hPhis := Φ.state_positive
  have hBd := S.field.bound_positive
  have hRs := S.stateRadius_positive
  have hγ := imbalanceGap_pos (mixedRoomData S)
  set Λ : ℝ := (fastImbalanceSize S : ℝ) with hΛdef
  have hΛ : 0 ≤ Λ := NNReal.coe_nonneg _
  set E : ℝ := 2 * S.field.bound * 2 ^ (S.left.count + S.right.count) * (2 / S.stateRadius + 1)
    with hEdef
  have hE : 0 < E := by positivity
  set L : ℝ := 32 * S.field.bound * 2 ^ (S.left.count + S.right.count) * (2 / S.stateRadius + 1) /
    S.stateRadius with hLdef
  have hL : 0 < L := by positivity
  set LI : ℝ := L + 4 * E + 4 * S.field.bound * 2 ^ (S.left.count + S.right.count) with hLIdef
  have hLI : 0 < LI := by positivity
  set EI : ℝ := Real.exp ((imbalanceGap (mixedRoomData S))⁻¹ * E + S.stateRadius / 8) *
    (S.stateRadius / 16 + 1) with hEIdef
  have hEI : 0 < EI := by positivity
  set K : ℝ := 2 * Λ + LI with hKdef
  have hKpos : 0 < K := by positivity
  have hreta : 2 * Z.parameterRadius ≤ S.parameterRadius := by linarith
  have hrv : 2 * Z.inputRadius ≤ S.stateRadius / 16 := by linarith
  have hcenter : (S.stateCenter : ℂ) = 0 := by rw [S.damped_center h]; simp
  have hw4 : 4 * (4 * Z.amplitude) ≤ S.profileRadius := by linarith
  refine ⟨1 / K, by positivity, EI, hEI.le,
    fastBlockDisk_of hKpos (by positivity) (by rw [one_div, inv_mul_cancel₀ hKpos.ne']) ?_ ?_⟩
  · intro μ
    refine fastInputSubstitution_inverseSlope_germ S h hrv hreta (by positivity) ?_ μ
    rw [div_mul_eq_mul_div, one_mul, div_le_one hKpos, hKdef, hLIdef]
    have h4 : 0 ≤ 4 * S.field.bound * 2 ^ (S.left.count + S.right.count) := by positivity
    linarith [hΛdef, hLdef]
  · intro D s y hy hs ν hν
    have hη : ‖y.2 - complexify S.parameterCenter‖ < S.parameterRadius := lt_of_lt_of_le hy.2 hreta
    have hv : ‖y.1‖ < S.stateRadius / 16 := by
      have := hy.1
      rw [hcenter, sub_zero] at this
      linarith
    obtain ⟨hDle, hbigle⟩ := slope_conditions hΛ hLI.le hs
    exact fastInputSubstitution_norm_le_of_large_slope S h hη hv (by positivity) hw4 hDle hbigle ν hν

/-- Disk data of the substituted output fibers, with a radius constant independent of the order.
Source: `08-mixed.tex:918–927,1084–1118`. -/
theorem fastFiber_blockDisk {S : MixedSpec} (h : S.damped = true) (G : MixedTreeCoefficients S)
    (Φ : MixedFastChartLibrary S) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ FastBlockDisk S c C (4 * (mixedDampedSize G Φ).amplitude)
      (2 * (mixedDampedSize G Φ).inputRadius) (2 * (mixedDampedSize G Φ).parameterRadius)
      (fun μ c y => mixedDetuningSubstitution S (fastFiber S m) (fastBeta S) (c, 0, y.2) μ) := by
  set Z := mixedDampedSize G Φ with hZ
  have ha := Z.amplitude_positive
  have hchartA := Z.chart_amplitude
  have hPhiA := Φ.amplitude_inside
  have hchartP := Z.chart_parameter
  have hPhiP := Φ.parameter_inside
  have hp := Z.parameter_positive
  have hPhip := Φ.parameter_positive
  set Λ : ℝ := (fastImbalanceSize S : ℝ) with hΛdef
  have hΛ : 0 ≤ Λ := NNReal.coe_nonneg _
  have hw4 : 4 * (4 * Z.amplitude) ≤ S.profileRadius := by linarith
  have hreta : 2 * Z.parameterRadius ≤ S.parameterRadius := by linarith
  obtain ⟨c0, hc0, hgerm⟩ := fastFiberSubstitution_inverseSlope_germ_uniform S h
    (rv := 2 * Z.inputRadius) hreta
  obtain ⟨L, hbound⟩ := fastFiberSubstitution_norm_le_of_large_slope_uniform S h (4 * Z.amplitude)
    (by positivity) hw4
  set K : ℝ := 2 * Λ + (|L| + 1) with hKdef
  have hKpos : 0 < K := by positivity
  set c : ℝ := min c0 (1 / K) with hcdef
  have hc : 0 < c := lt_min hc0 (by positivity)
  have hcK : c * K ≤ 1 := by
    have h1 : c ≤ 1 / K := min_le_right _ _
    calc c * K ≤ 1 / K * K := mul_le_mul_of_nonneg_right h1 hKpos.le
      _ = 1 := by rw [one_div, inv_mul_cancel₀ hKpos.ne']
  refine ⟨c, hc, fun m => ?_⟩
  obtain ⟨C, hC, hb⟩ := hbound m
  refine ⟨C, hC, fastBlockDisk_of hKpos hc hcK (fun μ => hgerm m c hc (min_le_left _ _) μ) ?_⟩
  intro D s y hy hs ν hν
  have hη : ‖y.2 - complexify S.parameterCenter‖ < S.parameterRadius := lt_of_lt_of_le hy.2 hreta
  obtain ⟨hDle, hbigle⟩ := slope_conditions hΛ (by positivity) hs
  exact hb y.2 hη s D hDle (le_trans (le_abs_self L) (by linarith)) ν hν

theorem finiteFastPolynomial_congr_deg {n N : ℕ} {a b : (Fin n → ℕ) → ℂ}
    (hab : ∀ κ, additiveFastDegree κ ≤ N → a κ = b κ) :
    finiteFastPolynomial N a = finiteFastPolynomial N b := by
  unfold finiteFastPolynomial
  refine Finset.sum_congr rfl (fun κ hκ => ?_)
  rw [hab _ (Finset.mem_filter.mp hκ).2]

theorem fastCoefficientPower_congr_deg {S : MixedSpec} {a b : MixedFastIndex S → ℂ} (ell : ℕ)
    {μ : MixedFastIndex S} (hab : ∀ κ, additiveFastDegree κ ≤ additiveFastDegree μ → a κ = b κ) :
    fastCoefficientPower a ell μ = fastCoefficientPower b ell μ := by
  unfold fastCoefficientPower
  rw [finiteFastPolynomial_congr_deg hab]

theorem additiveFastDegree_mono {n : ℕ} {ν μ : Fin n → ℕ} (h : ν ≤ μ) :
    additiveFastDegree ν ≤ additiveFastDegree μ :=
  Finset.sum_le_sum fun i _ => h i

theorem analyticOnNhd_fastCoefficientPower {S : MixedSpec} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} (D ell : ℕ) (F : MixedFastIndex S → E → ℂ)
    (hF : ∀ ν, additiveFastDegree ν ≤ D → AnalyticOnNhd ℂ (F ν) U) (μ : MixedFastIndex S)
    (hμ : additiveFastDegree μ ≤ D) :
    AnalyticOnNhd ℂ (fun p => fastCoefficientPower (fun ν => F ν p) ell μ) U := by
  have := analyticOnNhd_finiteFastPolynomial_pow_mul_coeff (U := U) (additiveFastDegree μ) ell 0 F F
    (fun ν hν => hF ν (hν.trans hμ)) (fun ν hν => hF ν (hν.trans hμ)) (Finsupp.equivFunOnFinite.symm μ)
  simpa [fastCoefficientPower] using this

private theorem ser_cf_eq {n : ℕ} (s : FastSeries n) : ser (fun κ => cf s κ) = s :=
  ser_ext fun κ => cf_ser _ _

theorem norm_mul_pow_le_of_ennreal {x : ℂ} {w' : ℝ≥0} {d : ℕ} {X : ℝ} (hX : 0 ≤ X)
    (h : (‖x‖₊ : ℝ≥0∞) * (w' : ℝ≥0∞) ^ d ≤ ENNReal.ofReal X) : ‖x‖ * (w' : ℝ) ^ d ≤ X := by
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, hX] using this

theorem summable_fastDegree_geometric (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun ν : Fin k → ℕ => x ^ additiveFastDegree ν) := by
  simpa using summable_fastDegree_poly_geometric k 0 hx0 hx1

/- Proof. Blocks: `fastGraph_blockDisk`, `fastBeta_blockDisk`, `fastInput_blockDisk` and the order-uniform
`fastFiber_blockDisk`, all restricted to the smallest radius constant `c`. For a pair `μ = (μout, μin)` of total
degree `D` and an inverse slope `h` of the disk of radius `c / (D + 1)`, every index read by the factor has degree at
most `D`, so the block bounds with weight `w = 4 a` hold there; with the smaller weight `w' = 7 a / 2` they give
`snorm ≤ C Q` on the indices of degree at most `D` (`snorm_degLE_le_of_pointwise`, `Q = ∑ (w'/w)^deg`). The coefficient
product and the powers are coefficients of power series products (`mixedCoefficientProduct_eq_cf`,
`fastCoefficientPower_eq_cf`), bounded by products of norms (`snorm_mul_le`, `snorm_pow_le`, `coeff_le_snorm`).
Majorant `A μ ell = M (degree B)^ell / ell! / w'^D`; against `(3/2)(2 a) = 3 a` it sums to
`M exp(degree B R) (∑ (6/7)^deg)^2`. The germs are the same finite expressions in the block germs. -/
set_option maxHeartbeats 2000000 in
/-- The endpoint factors have disk data at a constant `c` independent of the charge degree and of the balanced degree,
with majorants summable jointly over the endpoint pair and the balanced degree against any balanced radius `R ≥ 1`.
Source: `08-mixed.tex:918–940,1009–1022,1073–1137`. -/
theorem fastEndpointFactor_disk {S : MixedSpec} (h : S.damped = true) (G : MixedTreeCoefficients S)
    (Φ : MixedFastChartLibrary S) :
    ∃ c : ℝ, 0 < c ∧ ∀ (degree : ℕ) (R : ℝ), 1 ≤ R →
      ∃ A : (MixedFastIndex S × MixedFastIndex S) → ℕ → ℝ,
        (∀ ell, InverseSlopeDisk S (fun μ : MixedFastIndex S × MixedFastIndex S =>
            additiveFastDegree μ.1 + additiveFastDegree μ.2) c
          (2 * (mixedDampedSize G Φ).amplitude) (2 * (mixedDampedSize G Φ).inputRadius)
          (2 * (mixedDampedSize G Φ).parameterRadius) (fun μ => A μ ell)
          (fun μ c y => fastEndpointFactor S degree ell μ.1 μ.2 y.2 y.1 c)) ∧
        Summable (fun z : (MixedFastIndex S × MixedFastIndex S) × ℕ =>
          A z.1 z.2 * (3 / 2 * (2 * (mixedDampedSize G Φ).amplitude)) ^
            (additiveFastDegree z.1.1 + additiveFastDegree z.1.2) * R ^ z.2) := by
  classical
  set Z := mixedDampedSize G Φ with hZ
  have ha := Z.amplitude_positive
  obtain ⟨cG, hcG, CG, hCG, hG⟩ := fastGraph_blockDisk h G Φ
  obtain ⟨cB, hcB, CB, hCB, hB⟩ := fastBeta_blockDisk h G Φ
  obtain ⟨cI, hcI, CI, hCI, hI⟩ := fastInput_blockDisk h G Φ
  obtain ⟨cF, hcF, hF⟩ := fastFiber_blockDisk h G Φ
  set c : ℝ := min (min cG cB) (min cI cF) with hcdef
  have hc : 0 < c := lt_min (lt_min hcG hcB) (lt_min hcI hcF)
  have hG' := hG.mono hc.le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hB' := hB.mono hc.le (le_trans (min_le_left _ _) (min_le_right _ _))
  have hI' := hI.mono hc.le (le_trans (min_le_right _ _) (min_le_left _ _))
  refine ⟨c, hc, fun degree R hR => ?_⟩
  obtain ⟨CF, hCF, hF0⟩ := hF degree
  have hF' := hF0.mono hc.le (le_trans (min_le_right _ _) (min_le_right _ _))
  set w : ℝ := 4 * Z.amplitude with hwdef
  have hw0 : 0 < w := by positivity
  set w' : ℝ≥0 := ⟨7 / 2 * Z.amplitude, by positivity⟩ with hw'def
  have hw'val : (w' : ℝ) = 7 / 2 * Z.amplitude := rfl
  have hw'pos : 0 < (w' : ℝ) := by rw [hw'val]; positivity
  have hww : (w' : ℝ) < w := by rw [hw'val, hwdef]; linarith
  set Q : ℝ := ∑' ν : MixedFastIndex S, ((w' : ℝ) / w) ^ additiveFastDegree ν with hQdef
  have hQ : 0 ≤ Q := tsum_nonneg (fun _ => by positivity)
  set M : ℝ := CG + CF * Q * (CI * Q) ^ degree with hMdef
  have hM : 0 ≤ M := by positivity
  set Bq : ℝ := CB * Q with hBqdef
  have hBq : 0 ≤ Bq := by positivity
  set A : (MixedFastIndex S × MixedFastIndex S) → ℕ → ℝ := fun μ ell =>
    M * ((degree : ℝ) * Bq) ^ ell / (ell.factorial : ℝ) *
      ((w' : ℝ) ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2))⁻¹ with hAdef
  have hA0 : ∀ μ ell, 0 ≤ A μ ell := fun μ ell => by positivity
  -- the geometric factor
  have hratio : ∀ D : ℕ, ((w' : ℝ) ^ D)⁻¹ * (3 / 2 * (2 * Z.amplitude)) ^ D = (6 / 7 : ℝ) ^ D := by
    intro D
    rw [← inv_pow, ← mul_pow]
    congr 1
    rw [hw'val]
    field_simp
    ring
  have hpair : Summable (fun μ : MixedFastIndex S × MixedFastIndex S =>
      (6 / 7 : ℝ) ^ additiveFastDegree μ.1 * (6 / 7 : ℝ) ^ additiveFastDegree μ.2) :=
    (summable_fastDegree_geometric _ (by norm_num) (by norm_num)).mul_of_nonneg
      (summable_fastDegree_geometric _ (by norm_num) (by norm_num))
      (fun _ => by positivity) (fun _ => by positivity)
  have hAterm : ∀ μ ell, A μ ell * (3 / 2 * (2 * Z.amplitude)) ^
      (additiveFastDegree μ.1 + additiveFastDegree μ.2) =
      M * ((degree : ℝ) * Bq) ^ ell / (ell.factorial : ℝ) *
        ((6 / 7 : ℝ) ^ additiveFastDegree μ.1 * (6 / 7 : ℝ) ^ additiveFastDegree μ.2) := by
    intro μ ell
    rw [← pow_add, ← hratio]
    simp only [hAdef]
    ring
  -- block germs
  choose gG hgG hgGeq using hG'.1
  choose gB hgB hgBeq using hB'.1
  choose gI hgI hgIeq using hI'.1
  choose gF hgF hgFeq using hF'.1
  refine ⟨A, fun ell => ⟨fun μ => hA0 μ ell, ?_, ?_, ?_⟩, ?_⟩
  · -- summability for a fixed balanced degree
    refine (hpair.mul_left (M * ((degree : ℝ) * Bq) ^ ell / (ell.factorial : ℝ))).congr (fun μ => ?_)
    exact (hAterm μ ell).symm
  · -- germs
    intro μ
    set D : ℕ := additiveFastDegree μ.1 + additiveFastDegree μ.2 with hDdef
    set U : Set (ℂ × FastEndpointOrdinaryPoint S) :=
      Metric.ball (0 : ℂ) (c / ((D : ℝ) + 1)) ×ˢ fastEndpointOrdinaryRoom S
        (2 * Z.inputRadius) (2 * Z.parameterRadius) with hUdef
    have hsub : ∀ κ : MixedFastIndex S, additiveFastDegree κ ≤ D →
        U ⊆ Metric.ball (0 : ℂ) (c / ((additiveFastDegree κ : ℝ) + 1)) ×ˢ
          fastEndpointOrdinaryRoom S (2 * Z.inputRadius) (2 * Z.parameterRadius) :=
      fun κ hκ => Set.prod_mono (ball_div_succ_mono hc.le le_rfl hκ) Set.Subset.rfl
    have hd1 : additiveFastDegree μ.1 ≤ D := Nat.le_add_right _ _
    have hd2 : additiveFastDegree μ.2 ≤ D := Nat.le_add_left _ _
    have anG : ∀ κ, additiveFastDegree κ ≤ D → AnalyticOnNhd ℂ (gG κ) U :=
      fun κ hκ => (hgG κ).mono (hsub κ hκ)
    have anB : ∀ κ, additiveFastDegree κ ≤ D → AnalyticOnNhd ℂ (gB κ) U :=
      fun κ hκ => (hgB κ).mono (hsub κ hκ)
    have anI : ∀ κ, additiveFastDegree κ ≤ D → AnalyticOnNhd ℂ (gI κ) U :=
      fun κ hκ => (hgI κ).mono (hsub κ hκ)
    have anF : ∀ κ, additiveFastDegree κ ≤ D → AnalyticOnNhd ℂ (gF κ) U :=
      fun κ hκ => (hgF κ).mono (hsub κ hκ)
    refine ⟨fun p => if degree = 0 then (if ell = 0 ∧ μ.2 = 0 then gG μ.1 p else 0) else
        (degree : ℂ) ^ ell / (ell.factorial : ℂ) *
          mixedCoefficientProduct (fastCoefficientPower (fun ν => gB ν p) ell) (fun ν => gF ν p) μ.1 *
          fastCoefficientPower (fun ν => gI ν p) degree μ.2, ?_, ?_⟩
    · by_cases hdeg : degree = 0
      · by_cases hz : ell = 0 ∧ μ.2 = 0
        · simpa only [hdeg, hz, if_true, and_self] using anG μ.1 hd1
        · simp only [hdeg, hz, if_true, if_false]
          exact analyticOnNhd_const
      · simp only [hdeg, if_false]
        refine (analyticOnNhd_const.mul ?_).mul
          (analyticOnNhd_fastCoefficientPower D degree gI anI μ.2 hd2)
        exact analyticOnNhd_mixedCoefficientProduct
          (a := fun ν p => fastCoefficientPower (fun κ => gB κ p) ell ν) (b := gF)
          (fun ν hν => analyticOnNhd_fastCoefficientPower D ell gB anB ν
            ((additiveFastDegree_mono hν).trans hd1))
          (fun ν hν => anF ν ((additiveFastDegree_mono hν).trans hd1))
    · intro hh y hhb hh0 hy
      have hmem : ∀ κ : MixedFastIndex S, additiveFastDegree κ ≤ D →
          hh ∈ Metric.ball (0 : ℂ) (c / ((additiveFastDegree κ : ℝ) + 1)) :=
        fun κ hκ => ball_div_succ_mono hc.le le_rfl hκ hhb
      simp only [fastEndpointFactor]
      by_cases hdeg : degree = 0
      · by_cases hz : ell = 0 ∧ μ.2 = 0
        · simp only [hdeg, hz, if_true, and_self]
          exact hgGeq μ.1 hh y (hmem μ.1 hd1) hh0 hy
        · simp only [hdeg, hz, if_true, if_false]
      · simp only [hdeg, if_false]
        have hP : mixedCoefficientProduct (fastCoefficientPower (fun ν => gB ν (hh, y)) ell)
            (fun ν => gF ν (hh, y)) μ.1 =
            mixedCoefficientProduct (fastCoefficientPower (fun ν => fastBeta S ν (hh⁻¹, 0, y.2)) ell)
              (fun ν => mixedDetuningSubstitution S (fastFiber S degree) (fastBeta S) (hh⁻¹, 0, y.2) ν) μ.1 := by
          refine mixedCoefficientProduct_congr (fun ν hν => ?_) (fun ν hν => ?_)
          · refine fastCoefficientPower_congr_deg ell (fun κ hκ => ?_)
            exact hgBeq κ hh y (hmem κ (hκ.trans ((additiveFastDegree_mono hν).trans hd1))) hh0 hy
          · exact hgFeq ν hh y (hmem ν ((additiveFastDegree_mono hν).trans hd1)) hh0 hy
        have hQI : fastCoefficientPower (fun ν => gI ν (hh, y)) degree μ.2 =
            fastCoefficientPower (fun ν => mixedInputDetuningSubstitution S (fastInputLog S) (fastConstant S)
              (fastBeta S) (hh⁻¹, 0, y.2) y.1 ν) degree μ.2 :=
          fastCoefficientPower_congr_deg degree (fun κ hκ => hgIeq κ hh y (hmem κ (hκ.trans hd2)) hh0 hy)
        rw [hP, hQI]
  · -- bounds
    intro μ hh y hhb hh0 hy
    set D : ℕ := additiveFastDegree μ.1 + additiveFastDegree μ.2 with hDdef
    have hd1 : additiveFastDegree μ.1 ≤ D := Nat.le_add_right _ _
    have hd2 : additiveFastDegree μ.2 ≤ D := Nat.le_add_left _ _
    have hww' : ∀ d : ℕ, (w' : ℝ) ^ d ≤ w ^ d := fun d => pow_le_pow_left₀ hw'pos.le hww.le d
    simp only [fastEndpointFactor]
    by_cases hdeg : degree = 0
    · by_cases hz : ell = 0 ∧ μ.2 = 0
      · simp only [hdeg, hz, if_true, and_self]
        have hb := hG'.2 D hh y hhb hh0 hy μ.1 hd1
        have hD1 : D = additiveFastDegree μ.1 := by
          rw [hDdef, hz.2]; simp [additiveFastDegree]
        have hwp : 0 < (w' : ℝ) ^ additiveFastDegree μ.1 := pow_pos hw'pos _
        have hle : ‖fastGraph S μ.1 (hh⁻¹, 0, y.2)‖ * (w' : ℝ) ^ additiveFastDegree μ.1 ≤ M := by
          calc ‖fastGraph S μ.1 (hh⁻¹, 0, y.2)‖ * (w' : ℝ) ^ additiveFastDegree μ.1
              ≤ ‖fastGraph S μ.1 (hh⁻¹, 0, y.2)‖ * w ^ additiveFastDegree μ.1 :=
                mul_le_mul_of_nonneg_left (hww' _) (norm_nonneg _)
            _ ≤ CG := hb
            _ ≤ M := by rw [hMdef]; have : 0 ≤ CF * Q * (CI * Q) ^ degree := by positivity
                        linarith
        simp only [hAdef, hz.1, hdeg, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
          Nat.cast_zero, zero_mul, one_mul]
        rw [← hDdef, hD1, ← div_eq_mul_inv, le_div_iff₀ hwp]
        exact hle
      · simp only [hdeg, hz, if_true, if_false, norm_zero]
        exact hA0 μ ell
    · simp only [hdeg, if_false]
      -- block values at the slope
      set x : MixedChartParameter S := (hh⁻¹, 0, y.2) with hxdef
      set bβ : MixedFastIndex S → ℂ := fun ν => fastBeta S ν x with hbβ
      set bF : MixedFastIndex S → ℂ := fun ν =>
        mixedDetuningSubstitution S (fastFiber S degree) (fastBeta S) x ν with hbF
      set bI : MixedFastIndex S → ℂ := fun ν =>
        mixedInputDetuningSubstitution S (fastInputLog S) (fastConstant S) (fastBeta S) x y.1 ν with hbI
      set T : Set (MixedFastIndex S) := degLE Set.univ D with hTdef
      have hT : IsLowerSet T := isLowerSet_degLE (fun _ _ _ _ => Set.mem_univ _) D
      have sB : snorm T w' (ser bβ) ≤ ENNReal.ofReal Bq :=
        snorm_degLE_le_of_pointwise w' hww hCB D bβ (fun ν hν => hB'.2 D hh y hhb hh0 hy ν hν)
      have sF : snorm T w' (ser bF) ≤ ENNReal.ofReal (CF * Q) :=
        snorm_degLE_le_of_pointwise w' hww hCF D bF (fun ν hν => hF'.2 D hh y hhb hh0 hy ν hν)
      have sI : snorm T w' (ser bI) ≤ ENNReal.ofReal (CI * Q) :=
        snorm_degLE_le_of_pointwise w' hww hCI D bI (fun ν hν => hI'.2 D hh y hhb hh0 hy ν hν)
      have hPeq : mixedCoefficientProduct (fastCoefficientPower bβ ell) bF μ.1 =
          cf (ser bβ ^ ell * ser bF) μ.1 := by
        rw [mixedCoefficientProduct_eq_cf]
        congr 2
        rw [show fastCoefficientPower bβ ell = fun ν => cf (ser bβ ^ ell) ν from
          funext fun ν => fastCoefficientPower_eq_cf bβ ell ν]
        exact ser_cf_eq _
      have hIeq : fastCoefficientPower bI degree μ.2 = cf (ser bI ^ degree) μ.2 :=
        fastCoefficientPower_eq_cf bI degree μ.2
      have hPb : ‖mixedCoefficientProduct (fastCoefficientPower bβ ell) bF μ.1‖ *
          (w' : ℝ) ^ additiveFastDegree μ.1 ≤ Bq ^ ell * (CF * Q) := by
        rw [hPeq]
        refine norm_mul_pow_le_of_ennreal (by positivity) ?_
        calc (‖cf (ser bβ ^ ell * ser bF) μ.1‖₊ : ℝ≥0∞) * (w' : ℝ≥0∞) ^ additiveFastDegree μ.1
            ≤ snorm T w' (ser bβ ^ ell * ser bF) := coeff_le_snorm T w' _ ⟨Set.mem_univ _, hd1⟩
          _ ≤ snorm T w' (ser bβ ^ ell) * snorm T w' (ser bF) := snorm_mul_le hT w' _ _
          _ ≤ snorm T w' (ser bβ) ^ ell * snorm T w' (ser bF) := by
              gcongr
              exact snorm_pow_le hT w' _ ell
          _ ≤ ENNReal.ofReal Bq ^ ell * ENNReal.ofReal (CF * Q) := by gcongr
          _ = ENNReal.ofReal (Bq ^ ell * (CF * Q)) := by
              rw [ENNReal.ofReal_mul (pow_nonneg hBq ell), ENNReal.ofReal_pow hBq]
      have hIb : ‖fastCoefficientPower bI degree μ.2‖ * (w' : ℝ) ^ additiveFastDegree μ.2 ≤
          (CI * Q) ^ degree := by
        rw [hIeq]
        refine norm_mul_pow_le_of_ennreal (by positivity) ?_
        calc (‖cf (ser bI ^ degree) μ.2‖₊ : ℝ≥0∞) * (w' : ℝ≥0∞) ^ additiveFastDegree μ.2
            ≤ snorm T w' (ser bI ^ degree) := coeff_le_snorm T w' _ ⟨Set.mem_univ _, hd2⟩
          _ ≤ snorm T w' (ser bI) ^ degree := snorm_pow_le hT w' _ degree
          _ ≤ ENNReal.ofReal (CI * Q) ^ degree := by gcongr
          _ = ENNReal.ofReal ((CI * Q) ^ degree) := by rw [ENNReal.ofReal_pow (by positivity)]
      -- combine
      set P := mixedCoefficientProduct (fastCoefficientPower bβ ell) bF μ.1 with hPdef
      set I := fastCoefficientPower bI degree μ.2 with hIdef
      have hw1 : 0 < (w' : ℝ) ^ additiveFastDegree μ.1 := pow_pos hw'pos _
      have hw2 : 0 < (w' : ℝ) ^ additiveFastDegree μ.2 := pow_pos hw'pos _
      have hPI : ‖P‖ * ‖I‖ * ((w' : ℝ) ^ additiveFastDegree μ.1 * (w' : ℝ) ^ additiveFastDegree μ.2) ≤
          Bq ^ ell * M := by
        calc ‖P‖ * ‖I‖ * ((w' : ℝ) ^ additiveFastDegree μ.1 * (w' : ℝ) ^ additiveFastDegree μ.2)
            = (‖P‖ * (w' : ℝ) ^ additiveFastDegree μ.1) * (‖I‖ * (w' : ℝ) ^ additiveFastDegree μ.2) := by
              ring
          _ ≤ (Bq ^ ell * (CF * Q)) * ((CI * Q) ^ degree) :=
              mul_le_mul hPb hIb (by positivity) (by positivity)
          _ ≤ Bq ^ ell * M := by
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [hMdef]
              nlinarith [hCG]
      have hnorm : ‖(degree : ℂ) ^ ell / (ell.factorial : ℂ) * P * I‖ =
          (degree : ℝ) ^ ell / (ell.factorial : ℝ) * (‖P‖ * ‖I‖) := by
        rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
        ring
      rw [hnorm]
      have hWpos : 0 < (w' : ℝ) ^ additiveFastDegree μ.1 * (w' : ℝ) ^ additiveFastDegree μ.2 :=
        mul_pos hw1 hw2
      have hPI' : ‖P‖ * ‖I‖ ≤ Bq ^ ell * M *
          ((w' : ℝ) ^ additiveFastDegree μ.1 * (w' : ℝ) ^ additiveFastDegree μ.2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hWpos]
        exact hPI
      have hfac : (0 : ℝ) ≤ (degree : ℝ) ^ ell / (ell.factorial : ℝ) := by positivity
      calc (degree : ℝ) ^ ell / (ell.factorial : ℝ) * (‖P‖ * ‖I‖)
          ≤ (degree : ℝ) ^ ell / (ell.factorial : ℝ) * (Bq ^ ell * M *
              ((w' : ℝ) ^ additiveFastDegree μ.1 * (w' : ℝ) ^ additiveFastDegree μ.2)⁻¹) :=
            mul_le_mul_of_nonneg_left hPI' hfac
        _ = A μ ell := by
            simp only [hAdef]
            rw [pow_add, mul_pow]
            ring
  · -- joint summability
    have hexp := Real.summable_pow_div_factorial ((degree : ℝ) * Bq * R)
    refine ((hpair.mul_left M).mul_of_nonneg hexp (fun _ => by positivity)
      (fun _ => by positivity)).congr (fun z => ?_)

    rw [hAterm z.1 z.2]
    rw [mul_pow]
    ring

end Hilbert16.MixedLayers
