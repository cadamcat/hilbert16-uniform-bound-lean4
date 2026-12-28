import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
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
import Hilbert16.MixedLayers.FastFormalOperators
import Hilbert16.MixedLayers.FastFormalRecurrenceDefs
import Hilbert16.MixedLayers.FastFormalRecurrences
import Hilbert16.MixedLayers.FastHomological
import Hilbert16.MixedLayers.FastHomologicalDefs
import Hilbert16.MixedLayers.FastInverseSlopeNormal
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastRoomGap
import Hilbert16.MixedLayers.Pending.FastBetaInverseSlopeGerm
import Hilbert16.MixedLayers.Pending.FastBetaLargeSlope
import Hilbert16.MixedLayers.Pending.FastDegreePolyGeometric
import Hilbert16.MixedLayers.Pending.FastEndpointDataOfNormal
import Hilbert16.MixedLayers.Pending.FastEndpointNormalAssembly
import Hilbert16.MixedLayers.Pending.FastFiberSubstitutionUniformGerm
import Hilbert16.MixedLayers.Pending.FastFiberSubstitutionUniformLargeSlope
import Hilbert16.MixedLayers.Pending.FastGraphInverseSlopeGerm
import Hilbert16.MixedLayers.Pending.FastGraphLargeSlope
import Hilbert16.MixedLayers.Pending.FastInputSubstitutionGerm
import Hilbert16.MixedLayers.Pending.FastInputSubstitutionLargeSlope
import Hilbert16.MixedLayers.Pending.InverseSlopeNormalCriterion
import Hilbert16.MixedLayers.Rooms
/-! # Fixed-degree endpoint coefficient bounds on common radii -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- The output graph is inverse-slope normal on the fixed radii of the damped size.
Source: `08-mixed.tex:836–850,1084–1118`.

At each fast index the graph recurrence `(1 + h Δ) φ = h g(E, φ)` has a removable germ at zero inverse
slope, jointly analytic in the parameters on the fixed box; its fixed-degree coefficients are finite
compositions of field coefficients and `Δ`, bounded on finitely many intermediate fast radii. -/
theorem fastGraph_inverseSlopeNormal_from_homological {S : MixedSpec} (h : S.damped = true)
    (O : FastFormalOperatorBounds S) (R : FastFormalRecurrenceIdentities S) (H : FastInputHomologicalTools S)
    (G : MixedTreeCoefficients S) (Phi : MixedFastChartLibrary S) :
    InverseSlopeNormal S additiveFastDegree
      (2 * (mixedDampedSize G Phi).amplitude) (2 * (mixedDampedSize G Phi).inputRadius)
      (2 * (mixedDampedSize G Phi).parameterRadius)
      (fun μ c y => fastGraph S μ (c, 0, y.2)) := by
  classical
  set Z := mixedDampedSize G Phi with hZ
  have ha := Z.amplitude_positive
  have hchartA := Z.chart_amplitude
  have hPhiA := Phi.amplitude_inside
  have hchartP := Z.chart_parameter
  have hPhiP := Phi.parameter_inside
  have hp := Z.parameter_positive
  have hPhip := Phi.parameter_positive
  have hB := S.field.bound_positive
  have hRs := S.stateRadius_positive
  set Λ : ℝ := (fastImbalanceSize S : ℝ) with hΛdef
  have hΛ : 0 ≤ Λ := NNReal.coe_nonneg _
  set K : ℝ := 2 * Λ + 64 * S.field.bound * 2 ^ (S.left.count + S.right.count) / S.stateRadius
    with hKdef
  have hbig0 : 0 < 64 * S.field.bound * 2 ^ (S.left.count + S.right.count) / S.stateRadius := by
    positivity
  have hKpos : 0 < K := by positivity
  set c : ℝ := 1 / K with hcdef
  have hc : 0 < c := by positivity
  set w : ℝ := 4 * Z.amplitude with hwdef
  have hw0 : 0 < w := by positivity
  have hreta : 2 * Z.parameterRadius ≤ S.parameterRadius := by linarith
  refine InverseSlopeNormal.of_disk_bounds S additiveFastDegree hc _
    (fun μ => S.stateRadius / 4 / w ^ additiveFastDegree μ) (fun μ => by positivity) ?_ ?_ ?_
  · intro μ
    refine fastGraph_inverseSlope_germ S h hreta hc ?_ μ
    rw [hcdef, div_eq_mul_inv, one_mul, mul_comm 2, mul_assoc, inv_mul_le_iff₀ hKpos, mul_one]
    linarith
  · intro μ z y hz hz0 hy
    have hη : ‖y.2 - complexify S.parameterCenter‖ < S.parameterRadius := lt_of_lt_of_le hy.2 hreta
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hD1 : (0 : ℝ) < (additiveFastDegree μ : ℝ) + 1 := by positivity
    have hlarge : K * ((additiveFastDegree μ : ℝ) + 1) ≤ ‖z⁻¹‖ := by
      rw [norm_inv, le_inv_comm₀ (by positivity) hzpos]
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hceq : c / ((additiveFastDegree μ : ℝ) + 1) = (K * ((additiveFastDegree μ : ℝ) + 1))⁻¹ := by
        rw [hcdef]; field_simp
      rw [← hceq]; exact hz.le
    have hDnn : (0 : ℝ) ≤ (additiveFastDegree μ : ℝ) := Nat.cast_nonneg _
    have hDle : 2 * Λ * (additiveFastDegree μ : ℝ) ≤ ‖z⁻¹‖ := by
      refine le_trans ?_ hlarge
      rw [hKdef]
      nlinarith
    have hbigle : 64 * S.field.bound * 2 ^ (S.left.count + S.right.count) / S.stateRadius ≤ ‖z⁻¹‖ := by
      refine le_trans ?_ hlarge
      rw [hKdef]
      nlinarith
    have hw4 : 4 * w ≤ S.profileRadius := by rw [hwdef]; linarith
    have key := fastGraphCoeff_norm_le_of_large_slope S h hη hw0.le hw4 hDle hbigle μ le_rfl
    have hwpow : 0 < w ^ additiveFastDegree μ := pow_pos hw0 _
    change ‖fastGraphCoeff S z⁻¹ y.2 μ‖ ≤ S.stateRadius / 4 / w ^ additiveFastDegree μ
    rw [le_div_iff₀ hwpow]
    exact key
  · intro p
    have hs := (summable_fastDegree_poly_geometric (S.left.count + S.right.count) p
      (x := 1 / 2) (by norm_num) (by norm_num)).mul_left (S.stateRadius / 4)
    refine hs.congr (fun μ => ?_)
    have h2a : 2 * Z.amplitude = (1 / 2) * w := by rw [hwdef]; ring
    have hwpow : 0 < w ^ additiveFastDegree μ := pow_pos hw0 _
    rw [h2a, mul_pow]
    field_simp
    rw [← mul_pow, ← mul_pow, hwdef]
    ring_nf

/-- The balanced detuning is inverse-slope normal on the fixed radii of the damped size.
Source: `08-mixed.tex:836–850,1084–1118`. -/
theorem fastBeta_inverseSlopeNormal_from_homological {S : MixedSpec} (h : S.damped = true)
    (O : FastFormalOperatorBounds S) (R : FastFormalRecurrenceIdentities S) (H : FastInputHomologicalTools S)
    (G : MixedTreeCoefficients S) (Phi : MixedFastChartLibrary S) :
    InverseSlopeNormal S additiveFastDegree
      (2 * (mixedDampedSize G Phi).amplitude) (2 * (mixedDampedSize G Phi).inputRadius)
      (2 * (mixedDampedSize G Phi).parameterRadius)
      (fun μ c y => fastBeta S μ (c, 0, y.2)) := by
  classical
  set Z := mixedDampedSize G Phi with hZ
  have ha := Z.amplitude_positive
  have hchartA := Z.chart_amplitude
  have hPhiA := Phi.amplitude_inside
  have hchartP := Z.chart_parameter
  have hPhiP := Phi.parameter_inside
  have hp := Z.parameter_positive
  have hPhip := Phi.parameter_positive
  have hB := S.field.bound_positive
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
  set c : ℝ := 1 / K with hcdef
  have hc : 0 < c := by positivity
  set w : ℝ := 4 * Z.amplitude with hwdef
  have hw0 : 0 < w := by positivity
  have hreta : 2 * Z.parameterRadius ≤ S.parameterRadius := by linarith
  refine InverseSlopeNormal.of_disk_bounds S additiveFastDegree hc _
    (fun μ => E / w ^ additiveFastDegree μ) (fun μ => by positivity) ?_ ?_ ?_
  · intro μ
    refine fastBeta_inverseSlope_germ S h hreta hc ?_ μ
    rw [hcdef, div_eq_mul_inv, one_mul, mul_comm 2, mul_assoc, inv_mul_le_iff₀ hKpos, mul_one]
    linarith
  · intro μ z y hz hz0 hy
    have hη : ‖y.2 - complexify S.parameterCenter‖ < S.parameterRadius := lt_of_lt_of_le hy.2 hreta
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hD1 : (0 : ℝ) < (additiveFastDegree μ : ℝ) + 1 := by positivity
    have hlarge : K * ((additiveFastDegree μ : ℝ) + 1) ≤ ‖z⁻¹‖ := by
      rw [norm_inv, le_inv_comm₀ (by positivity) hzpos]
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hceq : c / ((additiveFastDegree μ : ℝ) + 1) = (K * ((additiveFastDegree μ : ℝ) + 1))⁻¹ := by
        rw [hcdef]; field_simp
      rw [← hceq]; exact hz.le
    have hDnn : (0 : ℝ) ≤ (additiveFastDegree μ : ℝ) := Nat.cast_nonneg _
    have hDle : 2 * Λ * (additiveFastDegree μ : ℝ) ≤ ‖z⁻¹‖ := by
      refine le_trans ?_ hlarge
      rw [hKdef]
      nlinarith
    have hbigle : L ≤ ‖z⁻¹‖ := by
      refine le_trans ?_ hlarge
      rw [hKdef]
      nlinarith
    have hw4 : 4 * w ≤ S.profileRadius := by rw [hwdef]; linarith
    have key := fastBeta_norm_le_of_large_slope S h hη hw0.le hw4 hDle hbigle μ le_rfl
    have hwpow : 0 < w ^ additiveFastDegree μ := pow_pos hw0 _
    change ‖fastBeta S μ (z⁻¹, 0, y.2)‖ ≤ E / w ^ additiveFastDegree μ
    rw [le_div_iff₀ hwpow]
    exact key
  · intro p
    have hs := (summable_fastDegree_poly_geometric (S.left.count + S.right.count) p
      (x := 1 / 2) (by norm_num) (by norm_num)).mul_left E
    refine hs.congr (fun μ => ?_)
    have h2a : 2 * Z.amplitude = (1 / 2) * w := by rw [hwdef]; ring
    have hwpow : 0 < w ^ additiveFastDegree μ := pow_pos hw0 _
    rw [h2a, mul_pow]
    field_simp
    rw [← mul_pow, ← mul_pow, hwdef]
    ring_nf

/-- The output fiber of a fixed order with the balanced detuning substituted is inverse-slope normal on
the fixed radii of the damped size. Source: `08-mixed.tex:918–927,1084–1118`. -/
theorem fastFiberSubstitution_inverseSlopeNormal_from_homological {S : MixedSpec} (h : S.damped = true)
    (O : FastFormalOperatorBounds S) (R : FastFormalRecurrenceIdentities S) (H : FastInputHomologicalTools S)
    (G : MixedTreeCoefficients S) (Phi : MixedFastChartLibrary S) (m : ℕ) :
    InverseSlopeNormal S additiveFastDegree
      (2 * (mixedDampedSize G Phi).amplitude) (2 * (mixedDampedSize G Phi).inputRadius)
      (2 * (mixedDampedSize G Phi).parameterRadius)
      (fun μ c y => mixedDetuningSubstitution S (fastFiber S m) (fastBeta S) (c, 0, y.2) μ) := by
  classical
  set Z := mixedDampedSize G Phi with hZ
  have ha := Z.amplitude_positive
  have hchartA := Z.chart_amplitude
  have hPhiA := Phi.amplitude_inside
  have hchartP := Z.chart_parameter
  have hPhiP := Phi.parameter_inside
  have hp := Z.parameter_positive
  have hPhip := Phi.parameter_positive
  set Λ : ℝ := (fastImbalanceSize S : ℝ) with hΛdef
  have hΛ : 0 ≤ Λ := NNReal.coe_nonneg _
  set w : ℝ := 4 * Z.amplitude with hwdef
  have hw0 : 0 < w := by positivity
  have hw4 : 4 * w ≤ S.profileRadius := by rw [hwdef]; linarith
  have hreta : 2 * Z.parameterRadius ≤ S.parameterRadius := by linarith
  obtain ⟨c0, hc0, hgerm0⟩ := fastFiberSubstitution_inverseSlope_germ_uniform S h
    (rv := 2 * Z.inputRadius) hreta
  have hgerm := hgerm0 m
  obtain ⟨L, hbound0⟩ := fastFiberSubstitution_norm_le_of_large_slope_uniform S h w hw0.le hw4
  obtain ⟨C, hC, hbound⟩ := hbound0 m
  set K : ℝ := 2 * Λ + |L| + 1 with hKdef
  have hKpos : 0 < K := by positivity
  set c : ℝ := min c0 (1 / K) with hcdef
  have hc : 0 < c := lt_min hc0 (by positivity)
  have hcK : c ≤ 1 / K := min_le_right _ _
  refine InverseSlopeNormal.of_disk_bounds S additiveFastDegree hc _
    (fun μ => C / w ^ additiveFastDegree μ) (fun μ => by positivity) ?_ ?_ ?_
  · intro μ
    exact hgerm c hc (min_le_left _ _) μ
  · intro μ z y hz hz0 hy
    have hη : ‖y.2 - complexify S.parameterCenter‖ < S.parameterRadius := lt_of_lt_of_le hy.2 hreta
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hD1 : (0 : ℝ) < (additiveFastDegree μ : ℝ) + 1 := by positivity
    have hlarge : K * ((additiveFastDegree μ : ℝ) + 1) ≤ ‖z⁻¹‖ := by
      rw [norm_inv, le_inv_comm₀ (by positivity) hzpos]
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hle : c / ((additiveFastDegree μ : ℝ) + 1) ≤ (K * ((additiveFastDegree μ : ℝ) + 1))⁻¹ := by
        have hKD : (K * ((additiveFastDegree μ : ℝ) + 1))⁻¹ =
            (1 / K) / ((additiveFastDegree μ : ℝ) + 1) := by
          field_simp
        rw [hKD]
        exact div_le_div_of_nonneg_right hcK hD1.le
      exact hz.le.trans hle
    have hDnn : (0 : ℝ) ≤ (additiveFastDegree μ : ℝ) := Nat.cast_nonneg _
    have habs := le_abs_self L
    have hDle : 2 * Λ * (additiveFastDegree μ : ℝ) ≤ ‖z⁻¹‖ := by
      refine le_trans ?_ hlarge
      rw [hKdef]
      nlinarith [abs_nonneg L]
    have hbigle : L ≤ ‖z⁻¹‖ := by
      refine le_trans ?_ hlarge
      rw [hKdef]
      nlinarith [abs_nonneg L]
    have key := hbound y.2 hη z⁻¹ (additiveFastDegree μ) hDle hbigle μ le_rfl
    have hwpow : 0 < w ^ additiveFastDegree μ := pow_pos hw0 _
    change ‖mixedDetuningSubstitution S (fastFiber S m) (fastBeta S) (z⁻¹, 0, y.2) μ‖ ≤
      C / w ^ additiveFastDegree μ
    rw [le_div_iff₀ hwpow]
    exact key
  · intro p
    have hs := (summable_fastDegree_poly_geometric (S.left.count + S.right.count) p
      (x := 1 / 2) (by norm_num) (by norm_num)).mul_left C
    refine hs.congr (fun μ => ?_)
    have h2a : 2 * Z.amplitude = (1 / 2) * w := by rw [hwdef]; ring
    have hwpow : 0 < w ^ additiveFastDegree μ := pow_pos hw0 _
    rw [h2a, mul_pow]
    field_simp
    rw [hwdef, show 4 * Z.amplitude / 2 = 1 / 2 * 4 * Z.amplitude by ring, mul_pow, mul_pow]
    ring

/-- The input coordinate with the balanced detuning substituted is inverse-slope normal on the fixed
radii of the damped size. Source: `08-mixed.tex:836–850,938–940,1084–1118`. -/
theorem fastInputSubstitution_inverseSlopeNormal_from_homological {S : MixedSpec} (h : S.damped = true)
    (O : FastFormalOperatorBounds S) (R : FastFormalRecurrenceIdentities S) (H : FastInputHomologicalTools S)
    (G : MixedTreeCoefficients S) (Phi : MixedFastChartLibrary S) :
    InverseSlopeNormal S additiveFastDegree
      (2 * (mixedDampedSize G Phi).amplitude) (2 * (mixedDampedSize G Phi).inputRadius)
      (2 * (mixedDampedSize G Phi).parameterRadius)
      (fun μ c y => mixedInputDetuningSubstitution S (fastInputLog S) (fastConstant S) (fastBeta S)
        (c, 0, y.2) y.1 μ) := by
  classical
  set Z := mixedDampedSize G Phi with hZ
  have ha := Z.amplitude_positive
  have hchartA := Z.chart_amplitude
  have hPhiA := Phi.amplitude_inside
  have hchartP := Z.chart_parameter
  have hPhiP := Phi.parameter_inside
  have hp := Z.parameter_positive
  have hPhip := Phi.parameter_positive
  have hchartI := Z.chart_input
  have hPhiI := Phi.state_inside
  have hi := Z.input_positive
  have hPhis := Phi.state_positive
  have hB := S.field.bound_positive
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
  set c : ℝ := 1 / K with hcdef
  have hc : 0 < c := by positivity
  set w : ℝ := 4 * Z.amplitude with hwdef
  have hw0 : 0 < w := by positivity
  have hreta : 2 * Z.parameterRadius ≤ S.parameterRadius := by linarith
  have hrv : 2 * Z.inputRadius ≤ S.stateRadius / 16 := by linarith
  have hcenter : (S.stateCenter : ℂ) = 0 := by rw [S.damped_center h]; simp
  refine InverseSlopeNormal.of_disk_bounds S additiveFastDegree hc _
    (fun μ => EI / w ^ additiveFastDegree μ) (fun μ => by positivity) ?_ ?_ ?_
  · intro μ
    refine fastInputSubstitution_inverseSlope_germ S h hrv hreta hc ?_ μ
    rw [hcdef, div_mul_eq_mul_div, one_mul, div_le_one hKpos, hKdef, hLIdef]
    have h4 : 0 ≤ 4 * S.field.bound * 2 ^ (S.left.count + S.right.count) := by positivity
    linarith [hΛdef, hLdef]
  · intro μ z y hz hz0 hy
    have hη : ‖y.2 - complexify S.parameterCenter‖ < S.parameterRadius := lt_of_lt_of_le hy.2 hreta
    have hv : ‖y.1‖ < S.stateRadius / 16 := by
      have := hy.1
      rw [hcenter, sub_zero] at this
      linarith
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hD1 : (0 : ℝ) < (additiveFastDegree μ : ℝ) + 1 := by positivity
    have hlarge : K * ((additiveFastDegree μ : ℝ) + 1) ≤ ‖z⁻¹‖ := by
      rw [norm_inv, le_inv_comm₀ (by positivity) hzpos]
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hceq : c / ((additiveFastDegree μ : ℝ) + 1) = (K * ((additiveFastDegree μ : ℝ) + 1))⁻¹ := by
        rw [hcdef]; field_simp
      rw [← hceq]; exact hz.le
    have hDnn : (0 : ℝ) ≤ (additiveFastDegree μ : ℝ) := Nat.cast_nonneg _
    have hDle : 2 * Λ * (additiveFastDegree μ : ℝ) ≤ ‖z⁻¹‖ := by
      refine le_trans ?_ hlarge
      rw [hKdef]
      nlinarith
    have hbigle : LI ≤ ‖z⁻¹‖ := by
      refine le_trans ?_ hlarge
      rw [hKdef]
      nlinarith
    have hw4 : 4 * w ≤ S.profileRadius := by rw [hwdef]; linarith
    have key := fastInputSubstitution_norm_le_of_large_slope S h hη hv hw0.le hw4 hDle hbigle μ le_rfl
    have hwpow : 0 < w ^ additiveFastDegree μ := pow_pos hw0 _
    change ‖mixedInputDetuningSubstitution S (fastInputLog S) (fastConstant S) (fastBeta S)
      (z⁻¹, 0, y.2) y.1 μ‖ ≤ EI / w ^ additiveFastDegree μ
    rw [le_div_iff₀ hwpow]
    exact key
  · intro p
    have hs := (summable_fastDegree_poly_geometric (S.left.count + S.right.count) p
      (x := 1 / 2) (by norm_num) (by norm_num)).mul_left EI
    refine hs.congr (fun μ => ?_)
    have h2a : 2 * Z.amplitude = (1 / 2) * w := by rw [hwdef]; ring
    have hwpow : 0 < w ^ additiveFastDegree μ := pow_pos hw0 _
    rw [h2a, mul_pow]
    field_simp
    rw [← mul_pow, ← mul_pow, hwdef]
    ring_nf

/-- The endpoint factors are inverse-slope normal on the fixed radii of the damped size, for every
inverse-slope degree at once. Source: `08-mixed.tex:1084–1118,1130–1135,1377–1400`. -/
theorem fastEndpointFactor_inverseSlopeNormal_from_homological {S : MixedSpec} (h : S.damped = true)
    (O : FastFormalOperatorBounds S) (R : FastFormalRecurrenceIdentities S) (H : FastInputHomologicalTools S)
    (G : MixedTreeCoefficients S) (Phi : MixedFastChartLibrary S) (degree ell : ℕ) :
    InverseSlopeNormal S
      (fun μ : MixedFastIndex S × MixedFastIndex S => additiveFastDegree μ.1 + additiveFastDegree μ.2)
      (2 * (mixedDampedSize G Phi).amplitude) (2 * (mixedDampedSize G Phi).inputRadius)
      (2 * (mixedDampedSize G Phi).parameterRadius)
      (fun μ c y => fastEndpointFactor S degree ell μ.1 μ.2 y.2 y.1 c) :=
  fastEndpointFactor_inverseSlopeNormal_of_blocks S degree ell
    (mul_pos two_pos (mixedDampedSize G Phi).amplitude_positive).le
    (fastGraph_inverseSlopeNormal_from_homological h O R H G Phi)
    (fastBeta_inverseSlopeNormal_from_homological h O R H G Phi)
    (fastFiberSubstitution_inverseSlopeNormal_from_homological h O R H G Phi degree)
    (fastInputSubstitution_inverseSlopeNormal_from_homological h O R H G Phi)

/-- Finite coefficient estimates and actual joint germ identification give normal endpoint data.
Source: `08-mixed.tex:1084–1118,1130–1135,1377–1400`. -/
theorem nonempty_fastEndpointCoefficientData_from_homological {S : MixedSpec} (h : S.damped = true)
    (O : FastFormalOperatorBounds S) (R : FastFormalRecurrenceIdentities S) (H : FastInputHomologicalTools S) (G : MixedTreeCoefficients S) (Phi : MixedFastChartLibrary S) (degree ell q : ℕ) :
    Nonempty (FastEndpointCoefficientData S degree ell q
      (2 * (mixedDampedSize G Phi).amplitude) (2 * (mixedDampedSize G Phi).inputRadius)
      (2 * (mixedDampedSize G Phi).parameterRadius)) :=
  fastEndpointCoefficientData_of_normal S degree ell q _ _ _
    (mul_pos two_pos (mixedDampedSize G Phi).amplitude_positive)
    (mul_pos two_pos (mixedDampedSize G Phi).input_positive)
    (mul_pos two_pos (mixedDampedSize G Phi).parameter_positive)
    (fastEndpointFactor_inverseSlopeNormal_from_homological h O R H G Phi degree ell)

/-- Formal coefficient bounds and joint removable-germ identification give the actual datum.
Source: `08-mixed.tex:1084–1118,1130–1135,1377–1400`.

The graph and input recurrences have been made concrete. Their finite-degree analytic estimates,
the balanced unit and finite-fiber recurrences, and identification with the actual inverse-slope
coefficient germs remain. All final ordinary and fast radii stay fixed before the formal degree. -/
theorem nonempty_fastEndpointCoefficientData_from_recurrences {S : MixedSpec} (h : S.damped = true)
    (O : FastFormalOperatorBounds S) (R : FastFormalRecurrenceIdentities S) (G : MixedTreeCoefficients S) (Phi : MixedFastChartLibrary S) (degree ell q : ℕ) :
    Nonempty (FastEndpointCoefficientData S degree ell q
      (2 * (mixedDampedSize G Phi).amplitude) (2 * (mixedDampedSize G Phi).inputRadius)
      (2 * (mixedDampedSize G Phi).parameterRadius)) := by
  exact nonempty_fastEndpointCoefficientData_from_homological h O R (fastInputHomologicalTools S)
    G Phi degree ell q

/-- The fixed-degree analytic recurrence supplies the endpoint coefficient datum.
Source: `08-mixed.tex:1084–1118,1130–1135,1377–1400`.

The diagonal operator loses only a strict fast-radius margin. The off-balance primitive and
balanced projection are bounded, and the compensated state inverse keeps the state disk.
At fixed inverse-slope degree use finitely many intermediate fast radii between two fixed
boxes; the final radii do not depend on that degree. Construct the graph, input and finite
fiber coefficients by their triangular formal recurrences, then identify them with the
normalized derivatives of the actual coefficientwise removable germs. A full analytic
inverse-slope series is not assumed. -/
theorem nonempty_fastEndpointCoefficientData_from_operators {S : MixedSpec} (h : S.damped = true)
    (O : FastFormalOperatorBounds S) (G : MixedTreeCoefficients S) (Phi : MixedFastChartLibrary S) (degree ell q : ℕ) :
    Nonempty (FastEndpointCoefficientData S degree ell q
      (2 * (mixedDampedSize G Phi).amplitude) (2 * (mixedDampedSize G Phi).inputRadius)
      (2 * (mixedDampedSize G Phi).parameterRadius)) := by
  exact nonempty_fastEndpointCoefficientData_from_recurrences h O (fastFormalRecurrenceIdentities S O)
    G Phi degree ell q

/-- Fixed inverse-slope coefficients have normal analytic majorants on common radii.
Source: `08-mixed.tex:1084–1118,1130–1135,1377–1400`. -/
theorem nonempty_fastEndpointCoefficientData {S : MixedSpec} (h : S.damped = true)
    (G : MixedTreeCoefficients S) (Phi : MixedFastChartLibrary S) (degree ell q : ℕ) :
    Nonempty (FastEndpointCoefficientData S degree ell q
      (2 * (mixedDampedSize G Phi).amplitude) (2 * (mixedDampedSize G Phi).inputRadius)
      (2 * (mixedDampedSize G Phi).parameterRadius)) := by
  exact nonempty_fastEndpointCoefficientData_from_operators h (fastFormalOperatorBounds S)
    G Phi degree ell q

end Hilbert16.MixedLayers
