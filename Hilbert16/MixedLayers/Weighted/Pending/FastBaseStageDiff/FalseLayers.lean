import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputCoordinate
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastBaseUniformBound
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.FastBaseStageDiff.DiskMarginWide
import Hilbert16.MixedLayers.Weighted.Pending.FastFalseAnalyticWide
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse
/-!
# The layers of a cutoff chart at a charge

At a chart point of the cutoff `N` with pole margin `δ` and a pole-free detuning disk of radius `‖D‖`, the balanced
quotient, the output layer and the input layer of a positive charge converge absolutely at every amplitude below half
the library's amplitude radius, and the charge term is bounded there by `K (1 + ‖c‖ + δ⁻¹)^P`, with `K, P` independent of
the cutoff, the point and the margin. Source: `08-mixed.tex:707–727,791–815,1007–1022`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

open Lean in
local macro "fastTaylorFalseHelper% " n:ident : term => do
  let base := Name.mkNum `_private.Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse 0
  pure (mkCIdent (base ++ `Hilbert16.MixedLayers ++ n.getId.eraseMacroScopes))

open Lean in
local macro "fastFalseWideHelper% " n:ident : term => do
  let base := Name.mkNum `_private.Hilbert16.MixedLayers.Weighted.Pending.FastFalseAnalyticWide 0
  pure (mkCIdent (base ++ `Hilbert16.MixedLayers ++ n.getId.eraseMacroScopes))

/-- The amplitudes of a coefficient point depend continuously on it. -/
theorem continuous_fastAmplitudes {S : MixedSpec} :
    Continuous (fun w : MixedCoefficientPoint S => fastAmplitudes w) := by
  refine continuous_pi fun i => ?_
  refine Fin.addCases (motive := fun i => Continuous fun w : MixedCoefficientPoint S => fastAmplitudes w i)
    (fun j => ?_) (fun j => ?_) i
  · simp only [fastAmplitudes, Fin.append_left]
    exact (continuous_apply j).comp continuous_fst
  · simp only [fastAmplitudes, Fin.append_right]
    exact (continuous_apply j).comp (continuous_fst.comp continuous_snd)

set_option maxHeartbeats 1600000 in
/-- The layers of a cutoff chart at a positive charge converge absolutely below half the amplitude radius, and the
charge term has a polynomial pole bound there, uniformly in the cutoff. -/
theorem fastStageFalse_layers {S : MixedSpec} (h : S.damped = true) (Φ : MixedFastChartLibrary S) (M r : ℕ)
    (hM : 1 ≤ M) (hr1 : 1 ≤ r) (hrM : r ≤ M) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ (K : ℝ) (P : ℕ), 0 ≤ K ∧ ∀ (N : ℕ) (hN : 1 ≤ N) (c Dv LDv q : ℂ) (pt : MixedCoefficientPoint S) (δ : ℝ),
      0 < δ → δ ≤ 1 →
      ((c, (0 : ℂ), pt.2.2.2) : MixedChartParameter S) ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius) →
      mixedChartPoleMargin S M (c, 0, pt.2.2.2) δ →
      (∀ z : ℂ, ‖z‖ ≤ ‖Dv‖ → mixedChartPoleFree S M c z) →
      ‖Dv‖ ≤ 1 / 2 → ‖LDv‖ ≤ L₀ → ‖q‖ ≤ 1 → ‖pt.2.2.1‖ < Φ.stateRadius →
      ‖fastAmplitudes pt‖ < Φ.amplitude / 2 →
      Summable (fun κ => ‖(Φ.chart N M hN hM).beta κ (c, 0, pt.2.2.2) * fastMonomial (fastAmplitudes pt) κ *
        Dv ^ (fastDampingSteps S false κ - 1)‖) ∧
      Summable (fun κ => ‖mixedDetuningSubstitution S ((Φ.chart N M hN hM).fiber r) (Φ.chart N M hN hM).beta
        (c, 0, pt.2.2.2) κ * fastMonomial (fastAmplitudes pt) κ * Dv ^ fastDampingSteps S false κ‖) ∧
      Summable (fun κ => ‖mixedInputDetuningSubstitution S (Φ.chart N M hN hM).inputLog
        (Φ.chart N M hN hM).inputConstant (Φ.chart N M hN hM).beta (c, 0, pt.2.2.2) pt.2.2.1 κ *
          fastMonomial (fastAmplitudes pt) κ * Dv ^ fastDampingSteps S true κ‖) ∧
      ‖fastChargeTerm S (Φ.chart N M hN hM).graph (Φ.chart N M hN hM).beta ((Φ.chart N M hN hM).fiber r)
        (Φ.chart N M hN hM).inputLog (Φ.chart N M hN hM).inputConstant r c Dv LDv q pt‖ ≤
        K * (1 + ‖c‖ + δ⁻¹) ^ P := by
  classical
  obtain ⟨Km, pm, hKm, hmero⟩ := Φ.meromorphic_bounds M hM
  set G : ℝ := ∑' μ : MixedFastIndex S, (1 / 2 : ℝ) ^ additiveFastDegree μ with hGdef
  have hG : 0 ≤ G := tsum_nonneg fun _ => by positivity
  set Km' : ℝ := Km * 4 ^ pm with hKm'
  have hKm'0 : 0 ≤ Km' := by positivity
  have hsR := Φ.state_positive
  have hA := Φ.amplitude_positive
  refine ⟨Real.exp ((r : ℝ) * (1 / 4) * L₀) * (2 * Km' * G) * (2 * Km' * G + 2 * Φ.stateRadius) ^ r,
    pm * (r + 1), by positivity, ?_⟩
  intro N hN c Dv LDv q pt δ hδ hδ1 hx hmar hpf hDv hLDv hq hv hamp
  set χ := Φ.chart N M hN hM with hχ
  set η₀ := pt.2.2.2 with hη₀
  -- the parameter space and the open set of coefficient points
  let U : Set (MixedCoefficientPoint S) := {w | ‖fastAmplitudes w‖ < Φ.amplitude / 2} ∩
      ({w | ‖w.2.2.1‖ < Φ.stateRadius} ∩ {w | ‖w.2.2.2 - complexify S.parameterCenter‖ < 4 * Φ.parameterRadius})
  have hUopen : IsOpen U := by
    refine (isOpen_lt (continuous_norm.comp continuous_fastAmplitudes) continuous_const).inter
      ((isOpen_lt ?_ continuous_const).inter (isOpen_lt ?_ continuous_const))
    · exact continuous_norm.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
    · exact continuous_norm.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        continuous_const)
  have hptU : pt ∈ U := ⟨hamp, hv, hx.2.2.2.1⟩
  have hUne : U.Nonempty := ⟨pt, hptU⟩
  -- the detuning disks
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  set ρ₁ : ℝ := max (3 * ‖Dv‖ / 4) (δ / (4 * M)) with hρ₁
  set ρ₀ : ℝ := max (‖Dv‖ / 2) (δ / (8 * M)) with hρ₀
  have hρ₀pos : 0 < ρ₀ := lt_max_of_lt_right (by positivity)
  have hρ₀₁ : ρ₀ < ρ₁ := by
    have h8 : δ / (8 * M) < δ / (4 * M) := by
      apply div_lt_div_of_pos_left hδ (by positivity); linarith
    refine max_lt ?_ (lt_of_lt_of_le h8 (le_max_right _ _))
    rcases eq_or_lt_of_le (norm_nonneg Dv) with h0 | h0
    · rw [← h0]; simp only [zero_div]; exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hDρ : ‖Dv‖ ≤ min 1 (2 * ρ₀) :=
    le_min (by linarith) (by have := le_max_left (‖Dv‖ / 2) (δ / (8 * M)); linarith)
  have hdisk : ∀ z ∈ Metric.ball (0 : ℂ) ρ₁,
      ((c, z, η₀) : MixedChartParameter S) ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius) ∧
        mixedChartPoleMargin S M (c, z, η₀) (δ / 4) := fun z hz =>
    fastStageDiff_disk_domain hM hδ hδ1 hDv hx hmar hpf (le_of_lt (mem_ball_zero_iff.mp hz))
  have hdomU : ∀ w ∈ U, ∀ z ∈ Metric.ball (0 : ℂ) ρ₁,
      ((c, z, w.2.2.2) : MixedChartParameter S) ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius) := by
    intro w hw z hz
    obtain ⟨⟨h1, h2, h3, _, h5, h6⟩, _⟩ := hdisk z hz
    exact ⟨h1, h2, h3, hw.2.2, h5, h6⟩
  set B : ℝ := Km * (1 + ‖c‖ + (δ / 4)⁻¹) ^ pm with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hmeroU : ∀ w ∈ U, ∀ z ∈ Metric.ball (0 : ℂ) ρ₁,
      (∀ μ, ‖χ.inputConstant μ (c, z, w.2.2.2)‖ ≤ B * Φ.amplitude⁻¹ ^ additiveFastDegree μ) ∧
      ∀ μ, ‖χ.fiber r μ (c, z, w.2.2.2)‖ ≤ B * Φ.amplitude⁻¹ ^ additiveFastDegree μ := by
    intro w hw z hz
    have hmz : mixedChartPoleMargin S M (c, z, w.2.2.2) (δ / 4) := (hdisk z hz).2
    obtain ⟨hs1, hb1, hfib⟩ := hmero N hN (c, z, w.2.2.2) (δ / 4) (hdomU w hw z hz) (by positivity)
      (by linarith) hmz
    obtain ⟨hs2, hb2⟩ := hfib r hr1 hrM
    have key : ∀ (g : MixedFastIndex S → ℂ), Summable (fun μ => ‖g μ‖ * Φ.amplitude ^ additiveFastDegree μ) →
        (∑' μ, ‖g μ‖ * Φ.amplitude ^ additiveFastDegree μ) ≤ B →
        ∀ μ, ‖g μ‖ ≤ B * Φ.amplitude⁻¹ ^ additiveFastDegree μ := by
      intro g hs hb μ
      have h1 : ‖g μ‖ * Φ.amplitude ^ additiveFastDegree μ ≤ B :=
        (hs.le_tsum μ (fun _ _ => by positivity)).trans hb
      have hpos : 0 < Φ.amplitude ^ additiveFastDegree μ := pow_pos hA _
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos]
      exact h1
    exact ⟨key _ hs1 hb1, key _ hs2 hb2⟩
  -- analytic data of the parameter maps
  let πη : MixedCoefficientPoint S →L[ℂ] ComplexSpace S.ordinaryDimension :=
    (ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))
  let πv : MixedCoefficientPoint S →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ _ _).comp ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))
  have hηan : AnalyticOnNhd ℂ (fun w : MixedCoefficientPoint S => w.2.2.2) U := πη.analyticOnNhd U
  have hampan : ∀ i, AnalyticOnNhd ℂ (fun w : MixedCoefficientPoint S => fastAmplitudes w i) U :=
    fun i => (fastFalseWideHelper% analyticOnNhd_fastAmplitudes_coord) U (ContinuousLinearMap.id ℂ _) i
  have hampU : ∀ w ∈ U, ‖fastAmplitudes w‖ ≤ Φ.amplitude / 2 := fun w hw => hw.1.le
  -- the output layer
  have hf := (fastTaylorFalseHelper% fastTaylorFalse_detuning_series) Φ h N M hN hM false (χ.fiber r)
    hUopen hUne (fun _ => c) (fun w => w.2.2.2) (fun w => fastAmplitudes w) (fun _ => Dv)
    analyticOnNhd_const hηan hampan analyticOnNhd_const hampU hρ₀pos hρ₀₁ hB0 (fun _ _ => hDρ) hdomU
    (χ.fiber_analytic r hr1 hrM) (fun w hw z hz μ => (hmeroU w hw z hz).2 μ)
  -- the input layer: constant part and integral part
  have hfc := (fastTaylorFalseHelper% fastTaylorFalse_detuning_series) Φ h N M hN hM true χ.inputConstant
    hUopen hUne (fun _ => c) (fun w => w.2.2.2) (fun w => fastAmplitudes w) (fun _ => Dv)
    analyticOnNhd_const hηan hampan analyticOnNhd_const hampU hρ₀pos hρ₀₁ hB0 (fun _ _ => hDρ) hdomU
    χ.constant_analytic (fun w hw z hz μ => (hmeroU w hw z hz).1 μ)
  have hx0U : ∀ w ∈ U, ((c, (0 : ℂ), w.2.2.2) : MixedChartParameter S) ∈
      mixedFastChartDomain S N M (4 * Φ.parameterRadius) := fun w hw =>
    hdomU w hw 0 (Metric.mem_ball_self (hρ₀pos.trans hρ₀₁))
  have hint := (fastTaylorFalseHelper% fastTaylorFalse_input_integral) Φ N M hN hM hUopen (fun _ => c)
    (fun w => w.2.2.2) (fun w => fastAmplitudes w) (fun _ => Dv) πv analyticOnNhd_const hηan hampan
    analyticOnNhd_const hampU (fun _ _ => by linarith) (fun w hw => hw.2.1) hx0U
  have hρ₁pos : 0 < ρ₁ := hρ₀pos.trans hρ₀₁
  have hsplit : ∀ μ,
      mixedInputDetuningSubstitution S χ.inputLog χ.inputConstant χ.beta (c, 0, η₀) pt.2.2.1 μ =
      mixedDetuningSubstitution S χ.inputConstant χ.beta (c, 0, η₀) μ +
        (pt.2.2.1 * ∫ s in (0 : ℝ)..1, mixedInputUnit χ.inputLog (c, 0, η₀) (pt.2.2.1 * (s : ℂ)) μ) := by
    intro μ
    apply (fastFalseWideHelper% mixedStateComposition_add_const_of_open) S
      (χ.beta_support 0 _ (Or.inr (Or.inr rfl))) Metric.isOpen_ball (Metric.mem_ball_self hρ₁pos)
    intro μ' z hz
    unfold mixedInputCoordinate
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hvs : ‖pt.2.2.1 * (s : ℂ)‖ < 4 * Φ.stateRadius := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      calc ‖pt.2.2.1‖ * s ≤ ‖pt.2.2.1‖ * 1 := mul_le_mul_of_nonneg_left hs.2 (norm_nonneg _)
        _ < 4 * Φ.stateRadius := by rw [mul_one]; linarith
    have heq : (fun μ'' => χ.inputLog μ'' ((c, z, η₀), pt.2.2.1 * (s : ℂ))) =
        fun μ'' => χ.inputLog μ'' ((c, 0, η₀), pt.2.2.1 * (s : ℂ)) := by
      funext μ''
      exact (χ.scalar_independent μ'' c z 0 η₀ (pt.2.2.1 * (s : ℂ))
        (hdomU pt hptU z hz) (hx0U pt hptU) hvs).2.1
    simp only [mixedInputUnit, heq]
  -- summability
  have hβsum : Summable (fun κ => ‖χ.beta κ (c, 0, η₀) * fastMonomial (fastAmplitudes pt) κ *
      Dv ^ (fastDampingSteps S false κ - 1)‖) := by
    have hx0 := hx0U pt hptU
    have hβ0 : ∀ μ, 0 ≤ χ.betaMajorant μ := fun μ => (norm_nonneg _).trans (χ.beta_bound μ _ hx0)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun κ => ?_) χ.beta_summable
    have hmon : ‖fastMonomial (fastAmplitudes pt) κ‖ ≤ (4 * Φ.amplitude) ^ additiveFastDegree κ := by
      refine (norm_fastMonomial_le_of_le _ κ (A := Φ.amplitude / 2)
        (fun i => (norm_le_pi_norm _ i).trans hamp.le)).trans ?_
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hD1 : ‖Dv ^ (fastDampingSteps S false κ - 1)‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (by linarith)
    rw [norm_mul, norm_mul]
    calc _ ≤ χ.betaMajorant κ * (4 * Φ.amplitude) ^ additiveFastDegree κ * 1 :=
          mul_le_mul (mul_le_mul (χ.beta_bound κ _ hx0) hmon (norm_nonneg _) (hβ0 κ)) hD1 (norm_nonneg _)
            (mul_nonneg (hβ0 κ) (by positivity))
      _ = _ := mul_one _
  have hOsum := summable_norm_iff.mpr (hf.2 pt hptU).2
  have hIsum : Summable (fun κ => ‖mixedInputDetuningSubstitution S χ.inputLog χ.inputConstant χ.beta
      (c, 0, η₀) pt.2.2.1 κ * fastMonomial (fastAmplitudes pt) κ * Dv ^ fastDampingSteps S true κ‖) := by
    refine summable_norm_iff.mpr ?_
    have h1 := (hfc.2 pt hptU).2
    have h2 := (hint.2 pt hptU).2
    refine (h1.add h2).congr fun κ => ?_
    simp only [hsplit κ, add_mul]
    rfl
  refine ⟨hβsum, hOsum, hIsum, ?_⟩
  -- the bound
  have hce := (fastTaylorFalseHelper% fastTaylorFalse_charge_estimate) Φ h N M r hN hM hr1 hrM hUopen hUne
    (fun _ => c) (fun _ => Dv) (fun _ => LDv) (fun _ => q) (ContinuousLinearMap.id ℂ _)
    analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const hampU
    (fun w hw => hw.2.1) hρ₀pos hρ₀₁ hB0 hL₀ (fun _ _ => hDρ) (fun _ _ => hLDv) (fun _ _ => hq) hdomU
    (fun w hw z hz μ => (hmeroU w hw z hz).1 μ) (fun w hw z hz μ => (hmeroU w hw z hz).2 μ)
  have hbd := hce.2 pt hptU
  refine hbd.trans ?_
  -- polynomial bound
  set X : ℝ := 1 + ‖c‖ + δ⁻¹ with hX
  have hX1 : 1 ≤ X := by have := inv_nonneg.mpr hδ.le; have := norm_nonneg c; linarith
  have hXpm : 1 ≤ X ^ pm := one_le_pow₀ hX1
  have hBle : B ≤ Km' * X ^ pm := by
    have h4 : 1 + ‖c‖ + (δ / 4)⁻¹ ≤ 4 * X := by
      rw [inv_div, hX]
      have : 4 / δ = 4 * δ⁻¹ := by ring
      rw [this]; have := norm_nonneg c; have := inv_nonneg.mpr hδ.le; nlinarith
    calc B = Km * (1 + ‖c‖ + (δ / 4)⁻¹) ^ pm := rfl
      _ ≤ Km * (4 * X) ^ pm := by gcongr
      _ = Km' * X ^ pm := by rw [mul_pow]; ring
  have hE := Real.exp_pos ((r : ℝ) * (1 / 4) * L₀)
  have h2BG : 2 * B * G ≤ 2 * Km' * G * X ^ pm := by
    calc 2 * B * G ≤ 2 * (Km' * X ^ pm) * G := by gcongr
      _ = _ := by ring
  have h2BGs : 2 * B * G + 2 * Φ.stateRadius ≤ (2 * Km' * G + 2 * Φ.stateRadius) * X ^ pm := by
    have : 2 * Φ.stateRadius ≤ 2 * Φ.stateRadius * X ^ pm := le_mul_of_one_le_right (by positivity) hXpm
    nlinarith
  calc Real.exp ((r : ℝ) * (1 / 4) * L₀) * (2 * B * G) * (2 * B * G + 2 * Φ.stateRadius) ^ r
      ≤ Real.exp ((r : ℝ) * (1 / 4) * L₀) * (2 * Km' * G * X ^ pm) *
          ((2 * Km' * G + 2 * Φ.stateRadius) * X ^ pm) ^ r := by
        gcongr
    _ = Real.exp ((r : ℝ) * (1 / 4) * L₀) * (2 * Km' * G) * (2 * Km' * G + 2 * Φ.stateRadius) ^ r *
          X ^ (pm * (r + 1)) := by
        rw [mul_pow, pow_mul X pm (r + 1), pow_succ']
        ring

end Hilbert16.MixedLayers
