import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputCoordinate
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastFalseAnalyticWide
import Hilbert16.MixedLayers.Weighted.Pending.FastJetParamAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseLate
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.Cost
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.DiskDomain
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.Freeze
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.GraphBeta
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.JointCauchy
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.MeroCoeff
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.RatioDomain
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.RatioMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.ShiftSlots
import Hilbert16.MixedLayers.Weighted.Pending.FastTsumAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastValueJointAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# Taylor coefficients of the cutoff-chart presentation values with a finite pole loss
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}


section FastTaylorEstimates

open MeasureTheory
open scoped ENNReal NNReal BigOperators Topology

open Lean in
local macro "fastFalseHelper% " n:ident : term => do
  let base := Name.mkNum `_private.Hilbert16.MixedLayers.Weighted.Pending.FastFalseAnalyticWide 0
  pure (mkCIdent (base ++ `Hilbert16.MixedLayers ++ n.getId.eraseMacroScopes))

local macro "norm_fastMonomial_le_of_norm_le" : term => `(fastFalseHelper% norm_fastMonomial_le_of_norm_le)
local macro "analyticOnNhd_fastMonomial_comp" : term => `(fastFalseHelper% analyticOnNhd_fastMonomial_comp)
local macro "analyticOnNhd_comp_fst" : term => `(fastFalseHelper% analyticOnNhd_comp_fst)
local macro "analyticOnNhd_snd_local" : term => `(fastFalseHelper% analyticOnNhd_snd_local)
local macro "summable_fastDegree_geometric_local" : term => `(fastFalseHelper% summable_fastDegree_geometric_local)
local macro "summable_nnreal_half_pow" : term => `(fastFalseHelper% summable_nnreal_half_pow)
local macro "finsuppPowNN" : term => `(fastFalseHelper% finsuppPowNN)
local macro "nnnorm_coeff_pow_le_finsuppPowNN" : term => `(fastFalseHelper% nnnorm_coeff_pow_le_finsuppPowNN)
local macro "ennreal_tsum_antidiagonal_mul" : term => `(fastFalseHelper% ennreal_tsum_antidiagonal_mul)
local macro "ennreal_tsum_finsuppPowNN" : term => `(fastFalseHelper% ennreal_tsum_finsuppPowNN)
local macro "summable_real_of_ennreal_tsum_lt_top" : term => `(fastFalseHelper% summable_real_of_ennreal_tsum_lt_top)
local macro "ennreal_tsum_le_of_real_tsum_le" : term => `(fastFalseHelper% ennreal_tsum_le_of_real_tsum_le)
local macro "finsuppPowNN_le_dampingSteps" : term => `(fastFalseHelper% finsuppPowNN_le_dampingSteps)
local macro "fastDampingSteps_superadd" : term => `(fastFalseHelper% fastDampingSteps_superadd)
local macro "mixedStateComposition_eq_sum_of_zero" : term => `(fastFalseHelper% mixedStateComposition_eq_sum_of_zero)
local macro "analyticOnNhd_mixedStateComposition_of_zero" : term => `(fastFalseHelper% analyticOnNhd_mixedStateComposition_of_zero)
local macro "analyticOnNhd_iteratedDeriv_snd_local" : term => `(fastFalseHelper% analyticOnNhd_iteratedDeriv_snd_local)

set_option maxHeartbeats 3200000 in

private theorem fastTaylorFalse_detuning_series {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    (Φ : MixedFastChartLibrary S) (hdamped : S.damped = true)
    (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) (input : Bool) (Arr : MixedChartArray S)
    {U : Set E} (hU_open : IsOpen U) (hU_nonempty : U.Nonempty)
    (c : E → ℂ) (η : E → ComplexSpace S.ordinaryDimension)
    (amp : E → ComplexSpace (S.left.count + S.right.count)) (Dv : E → ℂ)
    (hca : AnalyticOnNhd ℂ c U) (hηa : AnalyticOnNhd ℂ η U)
    (hamp_ana : ∀ i, AnalyticOnNhd ℂ (fun q => amp q i) U)
    (hDa : AnalyticOnNhd ℂ Dv U)
    (hamp_bound : ∀ q ∈ U, ‖amp q‖ ≤ Φ.amplitude / 2)
    {ρ₀ ρ₁ B_mero : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀₁ : ρ₀ < ρ₁)
    (hBmero_nonneg : 0 ≤ B_mero)
    (hD_bound : ∀ q ∈ U, ‖Dv q‖ ≤ min 1 (2 * ρ₀))
    (hdom_ball : ∀ q ∈ U, ∀ z ∈ Metric.ball (0 : ℂ) ρ₁,
      (c q, z, η q) ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    (hArr_ana : ∀ μ, AnalyticOnNhd ℂ (Arr μ)
      (mixedFastChartDomain S N M (4 * Φ.parameterRadius)))
    (hArr_bound : ∀ q ∈ U, ∀ z ∈ Metric.ball (0 : ℂ) ρ₁, ∀ μ,
      ‖Arr μ (c q, z, η q)‖ ≤ B_mero * Φ.amplitude⁻¹ ^ additiveFastDegree μ) :
    let χ := Φ.chart N M hN hM
    AnalyticOnNhd ℂ (fun q => fastLayerEval S input
      (fun μ => mixedDetuningSubstitution S Arr χ.beta (c q, 0, η q) μ)
      (amp q) (Dv q)) U ∧
    ∀ q ∈ U, ‖fastLayerEval S input
      (fun μ => mixedDetuningSubstitution S Arr χ.beta (c q, 0, η q) μ)
      (amp q) (Dv q)‖ ≤
        2 * B_mero * (∑' μ : MixedFastIndex S, (1 / 2 : ℝ) ^ additiveFastDegree μ) ∧
      Summable (fun μ => mixedDetuningSubstitution S Arr χ.beta (c q, 0, η q) μ *
        fastMonomial (amp q) μ * Dv q ^ fastDampingSteps S input μ) := by
  intro χ
  let d := S.left.count + S.right.count
  obtain ⟨q₀, hq₀U⟩ := hU_nonempty
  have hρ₁_pos : 0 < ρ₁ := hρ₀_pos.trans hρ₀₁
  have hx0_dom : ∀ q ∈ U, (c q, (0 : ℂ), η q) ∈
      mixedFastChartDomain S N M (4 * Φ.parameterRadius) :=
    fun q hq => hdom_ball q hq 0 (Metric.mem_ball_self hρ₁_pos)
  have hβ_nonneg : ∀ μ, 0 ≤ χ.betaMajorant μ := fun μ =>
    (norm_nonneg _).trans (χ.beta_bound μ _ (hx0_dom q₀ hq₀U))
  have hx0_ana : AnalyticOnNhd ℂ (fun q => (c q, (0 : ℂ), η q)) U :=
    hca.prod (analyticOnNhd_const.prod hηa)
  have hxz_ana : AnalyticOnNhd ℂ
      (fun qz : E × ℂ => (c qz.1, qz.2, η qz.1))
      (U ×ˢ Metric.ball (0 : ℂ) ρ₁) :=
    (analyticOnNhd_comp_fst hca).prod
      ((analyticOnNhd_snd_local _).prod (analyticOnNhd_comp_fst hηa))
  have hArr_deriv_ana : ∀ μ r, AnalyticOnNhd ℂ
      (fun q => iteratedDeriv r (fun z => Arr μ (c q, z, η q)) 0) U := by
    intro μ r
    have hcomp := (hArr_ana μ).comp hxz_ana
      (fun qz hqz => hdom_ball qz.1 hqz.1 qz.2 hqz.2)
    exact analyticOnNhd_iteratedDeriv_snd_local hU_open hρ₁_pos hcomp r
  have hβ_ana : ∀ μ, AnalyticOnNhd ℂ (fun q => χ.beta μ (c q, 0, η q)) U :=
    fun μ => (χ.beta_analytic μ).comp hx0_ana hx0_dom
  have hsub_ana : ∀ μ, AnalyticOnNhd ℂ
      (fun q => mixedDetuningSubstitution S Arr χ.beta (c q, 0, η q) μ) U := by
    intro μ
    unfold mixedDetuningSubstitution
    exact analyticOnNhd_mixedStateComposition_of_zero S hU_open
      (fun q _ => χ.beta_support 0 _ (Or.inr (Or.inr rfl))) hArr_deriv_ana hβ_ana
  have hcauchy : ∀ q ∈ U, ∀ μ r,
      ‖iteratedDeriv r (fun z => Arr μ (c q, z, η q)) 0 / (r.factorial : ℂ)‖ ≤
      B_mero * Φ.amplitude⁻¹ ^ additiveFastDegree μ * ρ₀⁻¹ ^ r := by
    intro q hq μ r
    have hslice : AnalyticOnNhd ℂ (fun z => Arr μ (c q, z, η q))
        (Metric.ball (0 : ℂ) ρ₁) :=
      (hArr_ana μ).comp (analyticOnNhd_const.prod (analyticOnNhd_id.prod analyticOnNhd_const))
        (fun z hz => hdom_ball q hq z hz)
    have hcl : closure (Metric.ball (0 : ℂ) ρ₀) ⊆ Metric.ball (0 : ℂ) ρ₁ :=
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hρ₀₁)
    have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le r hρ₀_pos
      ((hslice.differentiableOn.mono hcl).diffContOnCl)
      (fun z hz => hArr_bound q hq z
        (Metric.closedBall_subset_ball hρ₀₁ (Metric.sphere_subset_closedBall hz)) μ)
    have hfac : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hfac]
    calc
      ‖iteratedDeriv r (fun z => Arr μ (c q, z, η q)) 0‖ ≤
          (r.factorial : ℝ) * (B_mero * Φ.amplitude⁻¹ ^ additiveFastDegree μ) / ρ₀ ^ r := hbound
      _ = (B_mero * Φ.amplitude⁻¹ ^ additiveFastDegree μ * ρ₀⁻¹ ^ r) *
          (r.factorial : ℝ) := by rw [inv_pow, div_eq_mul_inv]; ring
  -- Construct q-independent summable majorant via ℝ≥0 / ℝ≥0∞
  let amp_r : ℝ≥0 := ⟨Φ.amplitude / 2, by positivity [Φ.amplitude_positive]⟩
  let d_max : ℝ≥0 := ⟨min 1 (2 * ρ₀), by positivity⟩
  let B_NN : ℝ≥0 := ⟨B_mero, hBmero_nonneg⟩
  let inv_amp : ℝ≥0 := ⟨Φ.amplitude⁻¹, inv_nonneg.mpr Φ.amplitude_positive.le⟩
  let inv_ρ₀ : ℝ≥0 := ⟨ρ₀⁻¹, inv_nonneg.mpr hρ₀_pos.le⟩
  let w_β : (Fin d →₀ ℕ) → ℝ≥0 := fun α =>
    if α ≠ 0 ∧ mixedChartImbalance S (⇑α) = 0 then
      ⟨χ.betaMajorant (⇑α), hβ_nonneg (⇑α)⟩
    else 0
  have hw_β_supp : ∀ α, w_β α ≠ 0 → α ≠ 0 ∧ mixedChartImbalance S (⇑α) = 0 := by
    intro α hne
    by_contra hnot
    simp [w_β, hnot] at hne
  let u_NN : (Fin d →₀ ℕ) → ℝ≥0 := fun α =>
    ∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α,
      ∑ r ∈ Finset.range ((∑ i, α i) + 1),
        (B_NN * (amp_r * inv_amp) ^ (∑ i, p_anti.1 i)) *
          (finsuppPowNN w_β r p_anti.2 * amp_r ^ (∑ i, p_anti.2 i) * (d_max * inv_ρ₀) ^ r)
  let G : ℝ := ∑' μ : MixedFastIndex S, (1 / 2 : ℝ) ^ additiveFastDegree μ
  have hGsum : Summable (fun μ : MixedFastIndex S => (1 / 2 : ℝ) ^ additiveFastDegree μ) :=
    summable_fastDegree_geometric_local d (by norm_num) (by norm_num)
  have hGnonneg : 0 ≤ G := tsum_nonneg (fun _ => by positivity)
  have hu_le : (∑' α : Fin d →₀ ℕ, (u_NN α : ℝ≥0∞)) ≤ ENNReal.ofReal (2 * B_mero * G) := by
    let f_κ : (Fin d →₀ ℕ) → ℝ≥0∞ := fun α =>
      ((B_NN * (amp_r * inv_amp) ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)
    let g_ν : ℕ → (Fin d →₀ ℕ) → ℝ≥0∞ := fun r α =>
      ((finsuppPowNN w_β r α * amp_r ^ (∑ i, α i) * (d_max * inv_ρ₀) ^ r : ℝ≥0) : ℝ≥0∞)
    have hu_le_r : ∀ α : Fin d →₀ ℕ,
        (u_NN α : ℝ≥0∞) ≤ ∑' r : ℕ, ∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α,
          f_κ p_anti.1 * g_ν r p_anti.2 := by
      intro α
      simp only [u_NN, ENNReal.ofNNReal_finsetSum]
      calc
        (∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α,
            ∑ r ∈ Finset.range ((∑ i, α i) + 1), f_κ p_anti.1 * g_ν r p_anti.2) =
            ∑ r ∈ Finset.range ((∑ i, α i) + 1),
              ∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α,
                f_κ p_anti.1 * g_ν r p_anti.2 := Finset.sum_comm
        _ ≤ ∑' r : ℕ, ∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α,
              f_κ p_anti.1 * g_ν r p_anti.2 := ENNReal.sum_le_tsum _
    have hS_κ_le : (∑' α : Fin d →₀ ℕ, f_κ α) ≤ ENNReal.ofReal (B_mero * G) := by
      have hratio : (amp_r * inv_amp : ℝ≥0) = 1 / 2 := by
        apply NNReal.coe_injective
        change (Φ.amplitude / 2) * Φ.amplitude⁻¹ = (1 / 2 : ℝ)
        field_simp [Φ.amplitude_positive.ne']
      have heq_tsum : (∑' α : Fin d →₀ ℕ, f_κ α) =
          ∑' μ : Fin d → ℕ, ENNReal.ofReal (B_mero * (1 / 2 : ℝ) ^ additiveFastDegree μ) := by
        rw [show (∑' α : Fin d →₀ ℕ, f_κ α) =
            ∑' μ : Fin d → ℕ, f_κ (Finsupp.equivFunOnFinite.symm μ) from
          (Finsupp.equivFunOnFinite.symm.tsum_eq _).symm]
        congr 1
        funext μ
        change ((B_NN * (amp_r * inv_amp) ^ (∑ i, μ i) : ℝ≥0) : ℝ≥0∞) = _
        rw [hratio, ← ENNReal.ofReal_coe_nnreal]
        congr 1
      rw [heq_tsum, ← ENNReal.ofReal_tsum_of_nonneg
        (fun μ => mul_nonneg hBmero_nonneg (by positivity)) (hGsum.mul_left B_mero),
        tsum_mul_left]
    have hb_le : (∑' α : Fin d →₀ ℕ, ((w_β α * amp_r ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) ≤
        ENNReal.ofReal (1 / 4) := by
      refine ennreal_tsum_le_of_real_tsum_le
        (fun α => w_β α * amp_r ^ (∑ i, α i))
        (fun μ => χ.betaMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ)
        (fun μ => mul_nonneg (hβ_nonneg μ) (pow_nonneg (by linarith [Φ.amplitude_positive]) _))
        χ.beta_summable (fun α => ?_) χ.beta_small.le
      have hamp_le : (amp_r : ℝ) ≤ 4 * Φ.amplitude := by
        change Φ.amplitude / 2 ≤ 4 * Φ.amplitude
        linarith [Φ.amplitude_positive]
      have hw_le : (w_β α : ℝ) ≤ χ.betaMajorant (⇑α) := by
        by_cases h : α ≠ 0 ∧ mixedChartImbalance S (⇑α) = 0
        · obtain ⟨h1, h2⟩ := h
          simp [w_β, h1, h2]
          exact le_rfl
        · simp [w_β, h, hβ_nonneg (⇑α)]
      change (w_β α : ℝ) * (amp_r : ℝ) ^ (∑ i, α i) ≤
        χ.betaMajorant (⇑α) * (4 * Φ.amplitude) ^ additiveFastDegree (⇑α)
      exact mul_le_mul hw_le
        (pow_le_pow_left₀ (NNReal.coe_nonneg amp_r) hamp_le _)
        (pow_nonneg (NNReal.coe_nonneg amp_r) _)
        (hβ_nonneg (⇑α))
    have hdρ_le : ((d_max * inv_ρ₀ : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
      have hle2 : ((d_max * inv_ρ₀ : ℝ≥0) : ℝ) ≤ 2 := by
        change min 1 (2 * ρ₀) * ρ₀⁻¹ ≤ 2
        calc
          min 1 (2 * ρ₀) * ρ₀⁻¹ ≤ (2 * ρ₀) * ρ₀⁻¹ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (inv_nonneg.mpr hρ₀_pos.le)
          _ = 2 := mul_inv_cancel_right₀ hρ₀_pos.ne' 2
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hle2
    have hS_r_le : (∑' r : ℕ, ∑' α : Fin d →₀ ℕ, g_ν r α) ≤ ENNReal.ofReal 2 := by
      have hg_eq : ∀ r : ℕ, (∑' α : Fin d →₀ ℕ, g_ν r α) ≤
          (((1 / 2 : ℝ≥0) : ℝ≥0∞)) ^ r := by
        intro r
        have hpull : (∑' α : Fin d →₀ ℕ, g_ν r α) =
            ((∑' α : Fin d →₀ ℕ, ((w_β α * amp_r ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) *
              ((d_max * inv_ρ₀ : ℝ≥0) : ℝ≥0∞)) ^ r := by
          calc
            (∑' α : Fin d →₀ ℕ, g_ν r α) =
                (∑' α : Fin d →₀ ℕ,
                  ((finsuppPowNN w_β r α * amp_r ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) *
                  (((d_max * inv_ρ₀ : ℝ≥0) : ℝ≥0∞) ^ r) := by
              simp only [g_ν, ENNReal.coe_mul, ENNReal.coe_pow]
              exact ENNReal.tsum_mul_right
            _ = (∑' α : Fin d →₀ ℕ, ((w_β α * amp_r ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) ^ r *
                  (((d_max * inv_ρ₀ : ℝ≥0) : ℝ≥0∞) ^ r) := by
              rw [ennreal_tsum_finsuppPowNN]
            _ = _ := (mul_pow _ _ r).symm
        rw [hpull]
        refine pow_le_pow_left' ?_ r
        calc
          (∑' α : Fin d →₀ ℕ, ((w_β α * amp_r ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) *
              ((d_max * inv_ρ₀ : ℝ≥0) : ℝ≥0∞) ≤
              ENNReal.ofReal (1 / 4) * ENNReal.ofReal 2 := mul_le_mul' hb_le hdρ_le
          _ = ENNReal.ofReal (1 / 2) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]
              congr 1
              norm_num
          _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_coe_nnreal]
              congr 1
      calc
        (∑' r : ℕ, ∑' α : Fin d →₀ ℕ, g_ν r α) ≤
            ∑' r : ℕ, (((1 / 2 : ℝ≥0) ^ r : ℝ≥0) : ℝ≥0∞) := by
          refine ENNReal.summable.tsum_le_tsum (fun r => ?_) ENNReal.summable
          rw [ENNReal.coe_pow]
          exact hg_eq r
        _ = ((∑' r : ℕ, (1 / 2 : ℝ≥0) ^ r : ℝ≥0) : ℝ≥0∞) :=
            (ENNReal.coe_tsum summable_nnreal_half_pow).symm
        _ = ENNReal.ofReal 2 := by
          rw [← ENNReal.ofReal_coe_nnreal]
          congr 1
          rw [NNReal.coe_tsum]
          simpa using tsum_geometric_two
    calc
      (∑' α : Fin d →₀ ℕ, (u_NN α : ℝ≥0∞)) ≤
          ∑' α : Fin d →₀ ℕ, ∑' r : ℕ, ∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α,
            f_κ p_anti.1 * g_ν r p_anti.2 :=
        ENNReal.summable.tsum_le_tsum hu_le_r ENNReal.summable
      _ = ∑' r : ℕ, ∑' α : Fin d →₀ ℕ, ∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α,
            f_κ p_anti.1 * g_ν r p_anti.2 := ENNReal.tsum_comm
      _ = ∑' r : ℕ, (∑' α : Fin d →₀ ℕ, f_κ α) * (∑' β : Fin d →₀ ℕ, g_ν r β) := by
        congr 1
        funext r
        exact ennreal_tsum_antidiagonal_mul f_κ (g_ν r)
      _ = (∑' α : Fin d →₀ ℕ, f_κ α) * ∑' r : ℕ, ∑' β : Fin d →₀ ℕ, g_ν r β :=
        ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (B_mero * G) * ENNReal.ofReal 2 :=
        mul_le_mul' hS_κ_le hS_r_le
      _ = ENNReal.ofReal (2 * B_mero * G) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hBmero_nonneg hGnonneg)]
        congr 1
        ring
  have hu_lt_top : (∑' α : Fin d →₀ ℕ, (u_NN α : ℝ≥0∞)) < ⊤ :=
    hu_le.trans_lt ENNReal.ofReal_lt_top
  let e_fin : (Fin d → ℕ) ≃ (Fin d →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have hu_summable : Summable (fun μ : MixedFastIndex S =>
      (u_NN (Finsupp.equivFunOnFinite.symm μ) : ℝ)) :=
    (e_fin.summable_iff (f := fun α => (u_NN α : ℝ))).mpr
      (summable_real_of_ennreal_tsum_lt_top u_NN hu_lt_top)
  have hterm_ana : ∀ μ, AnalyticOnNhd ℂ (fun q =>
      mixedDetuningSubstitution S Arr χ.beta
        (c q, 0, η q) μ *
        fastMonomial (amp q) μ *
        (Dv q) ^ fastDampingSteps S input μ) U :=
    fun μ => (hsub_ana μ).mul (analyticOnNhd_fastMonomial_comp hamp_ana μ) |>.mul
      (hDa.pow (fastDampingSteps S input μ))
  have hterm_bound : ∀ μ, ∀ q ∈ U,
      ‖mixedDetuningSubstitution S Arr χ.beta
          (c q, 0, η q) μ *
        fastMonomial (amp q) μ *
        (Dv q) ^ fastDampingSteps S input μ‖ ≤
      (u_NN (Finsupp.equivFunOnFinite.symm μ) : ℝ) := by
    intro μ q hqU
    let α₀ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
    let P_β : MvPolynomial (Fin d) ℂ :=
      finiteFastPolynomial (additiveFastDegree μ)
        (fun ν_idx => χ.beta ν_idx (c q, 0, η q))
    have hPβ_le : ∀ α : Fin d →₀ ℕ, ‖P_β.coeff α‖₊ ≤ w_β α := by
      intro α
      change ‖(finiteFastPolynomial (additiveFastDegree μ) _).coeff α‖₊ ≤ w_β α
      rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
      split_ifs with hdeg
      · by_cases hsupp : α ≠ 0 ∧ mixedChartImbalance S (⇑α) = 0
        · obtain ⟨hα0, himb⟩ := hsupp
          have hw_eq : (w_β α : ℝ) = χ.betaMajorant (⇑α) := by
            simp [w_β, hα0, himb]; rfl
          rw [← NNReal.coe_le_coe, coe_nnnorm, hw_eq]
          exact χ.beta_bound (⇑α) _ (hx0_dom q hqU)
        · have hzero : χ.beta (⇑α)
              (c q, 0, η q) = 0 := by
            apply χ.beta_support
            by_cases hα0 : α = 0
            · right; right; ext i; simp [hα0]
            · left; exact fun himb => hsupp ⟨hα0, himb⟩
          simp [hzero]
      · simp
    have hpow_coeff := nnnorm_coeff_pow_le_finsuppPowNN P_β w_β hPβ_le
    have hexp_sub : mixedDetuningSubstitution S Arr χ.beta
        (c q, 0, η q) μ =
        ∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α₀,
          ∑ r ∈ Finset.range (additiveFastDegree μ + 1),
            (iteratedDeriv r
              (fun z => Arr (fun i => p_anti.1 i)
                (c q, z, η q)) 0 /
              (r.factorial : ℂ)) * (P_β ^ r).coeff p_anti.2 :=
      mixedStateComposition_eq_sum_of_zero S _
        (χ.beta_support 0 _ (Or.inr (Or.inr rfl))) μ
    have hamp_le : ‖amp q‖ ≤ (amp_r : ℝ) := hamp_bound q hqU
    have hmon_le : ‖fastMonomial (amp q) μ‖ ≤
        (amp_r : ℝ) ^ additiveFastDegree μ :=
      norm_fastMonomial_le_of_norm_le _ μ (NNReal.coe_nonneg amp_r) hamp_le
    have hDv_le : ‖(Dv q) ^ fastDampingSteps S input μ‖ ≤
        (d_max : ℝ) ^ fastDampingSteps S input μ := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hD_bound q hqU) _
    have hα₀_deg : (∑ i, α₀ i) = additiveFastDegree μ :=
      Finset.sum_congr rfl fun _ _ => rfl
    rw [norm_mul, norm_mul, hexp_sub]
    calc
      ‖∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α₀,
          ∑ r ∈ Finset.range (additiveFastDegree μ + 1),
            (iteratedDeriv r
              (fun z => Arr (fun i => p_anti.1 i)
                (c q, z, η q)) 0 /
              (r.factorial : ℂ)) * (P_β ^ r).coeff p_anti.2‖ *
          ‖fastMonomial (amp q) μ‖ *
          ‖(Dv q) ^ fastDampingSteps S input μ‖ ≤
        (∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α₀,
          ∑ r ∈ Finset.range (additiveFastDegree μ + 1),
            ‖iteratedDeriv r
              (fun z => Arr (fun i => p_anti.1 i)
                (c q, z, η q)) 0 /
              (r.factorial : ℂ)‖ * ‖(P_β ^ r).coeff p_anti.2‖) *
          (amp_r : ℝ) ^ additiveFastDegree μ *
          (d_max : ℝ) ^ fastDampingSteps S input μ := by
        have hsum_norm :
            ‖∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α₀,
              ∑ r ∈ Finset.range (additiveFastDegree μ + 1),
                (iteratedDeriv r
                  (fun z => Arr (fun i => p_anti.1 i)
                    (c q, z, η q)) 0 /
                  (r.factorial : ℂ)) * (P_β ^ r).coeff p_anti.2‖ ≤
            ∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α₀,
              ∑ r ∈ Finset.range (additiveFastDegree μ + 1),
                ‖iteratedDeriv r
                  (fun z => Arr (fun i => p_anti.1 i)
                    (c q, z, η q)) 0 /
                  (r.factorial : ℂ)‖ * ‖(P_β ^ r).coeff p_anti.2‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p_anti _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
          rw [norm_mul]
        gcongr
      _ ≤ (u_NN α₀ : ℝ) := by
        simp only [u_NN, hα₀_deg, NNReal.coe_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun p_anti hp_anti => ?_
        have hp_add : p_anti.1 + p_anti.2 = α₀ :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp hp_anti
        have hdeg_split : additiveFastDegree μ = (∑ i, p_anti.1 i) + ∑ i, p_anti.2 i := by
          rw [← hα₀_deg, ← hp_add]
          simp [Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun r _ => ?_
        have hc_r := hcauchy q hqU (fun i => p_anti.1 i) r
        have hp_r : ‖(P_β ^ r).coeff p_anti.2‖ ≤ (finsuppPowNN w_β r p_anti.2 : ℝ) :=
          NNReal.coe_le_coe.mpr (hpow_coeff r p_anti.2)
        have hd_step : (finsuppPowNN w_β r p_anti.2 : ℝ) *
            (d_max : ℝ) ^ fastDampingSteps S input μ ≤
            (finsuppPowNN w_β r p_anti.2 : ℝ) * (d_max : ℝ) ^ r := by
          by_cases hpow0 : finsuppPowNN w_β r p_anti.2 = 0
          · simp [hpow0]
          · have hr_le_p2 : r ≤ fastDampingSteps S input (⇑p_anti.2) :=
              finsuppPowNN_le_dampingSteps S hdamped input w_β hw_β_supp r p_anti.2 hpow0
            have hμ_eq_add : μ = (⇑p_anti.1) + (⇑p_anti.2) := by
              funext i
              change α₀ i = p_anti.1 i + p_anti.2 i
              rw [← hp_add, Finsupp.add_apply]
            have hr_le_μ : r ≤ fastDampingSteps S input μ := by
              rw [hμ_eq_add]
              exact (hr_le_p2.trans (Nat.le_add_left _ _)).trans
                (fastDampingSteps_superadd S hdamped input _ _)
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (NNReal.coe_nonneg d_max) (min_le_left 1 (2 * ρ₀)) hr_le_μ)
              (NNReal.coe_nonneg _)
        have hΦ_amp_pos : 0 < Φ.amplitude := Φ.amplitude_positive
        calc
          ‖iteratedDeriv r
              (fun z => Arr (fun i => p_anti.1 i)
                (c q, z, η q)) 0 /
              (r.factorial : ℂ)‖ * ‖(P_β ^ r).coeff p_anti.2‖ *
              (amp_r : ℝ) ^ additiveFastDegree μ *
              (d_max : ℝ) ^ fastDampingSteps S input μ ≤
            (B_mero * (Φ.amplitude⁻¹) ^ (∑ i, p_anti.1 i) * (ρ₀⁻¹) ^ r) *
              (finsuppPowNN w_β r p_anti.2 : ℝ) *
              ((amp_r : ℝ) ^ (∑ i, p_anti.1 i) * (amp_r : ℝ) ^ (∑ i, p_anti.2 i)) *
              (d_max : ℝ) ^ fastDampingSteps S input μ := by
            rw [hdeg_split, pow_add]
            have hc_r' : ‖iteratedDeriv r
                (fun z => Arr (fun i => p_anti.1 i)
                  (c q, z, η q)) 0 /
                (r.factorial : ℂ)‖ ≤
                B_mero * (Φ.amplitude⁻¹) ^ (∑ i, p_anti.1 i) * (ρ₀⁻¹) ^ r := hc_r
            gcongr
          _ = (B_mero * (Φ.amplitude⁻¹) ^ (∑ i, p_anti.1 i) * (ρ₀⁻¹) ^ r *
                (amp_r : ℝ) ^ (∑ i, p_anti.1 i) * (amp_r : ℝ) ^ (∑ i, p_anti.2 i)) *
              ((finsuppPowNN w_β r p_anti.2 : ℝ) *
                (d_max : ℝ) ^ fastDampingSteps S input μ) := by ring
          _ ≤ (B_mero * (Φ.amplitude⁻¹) ^ (∑ i, p_anti.1 i) * (ρ₀⁻¹) ^ r *
                (amp_r : ℝ) ^ (∑ i, p_anti.1 i) * (amp_r : ℝ) ^ (∑ i, p_anti.2 i)) *
              ((finsuppPowNN w_β r p_anti.2 : ℝ) * (d_max : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hd_step (by positivity)
          _ = (((B_NN * (amp_r * inv_amp) ^ (∑ i, p_anti.1 i)) *
                (finsuppPowNN w_β r p_anti.2 * amp_r ^ (∑ i, p_anti.2 i) *
                  (d_max * inv_ρ₀) ^ r) : ℝ≥0) : ℝ) := by
            have hB_NN : (B_NN : ℝ) = B_mero := rfl
            have hinv_amp : (inv_amp : ℝ) = Φ.amplitude⁻¹ := rfl
            have hinv_ρ₀ : (inv_ρ₀ : ℝ) = ρ₀⁻¹ := rfl
            simp only [NNReal.coe_mul, NNReal.coe_pow]
            rw [hB_NN, hinv_amp, hinv_ρ₀, mul_pow, mul_pow]
            ring
  have hu_real_le : (∑' μ : MixedFastIndex S,
      (u_NN (Finsupp.equivFunOnFinite.symm μ) : ℝ)) ≤ 2 * B_mero * G := by
    have heq : ENNReal.ofReal (∑' μ : MixedFastIndex S,
        (u_NN (Finsupp.equivFunOnFinite.symm μ) : ℝ)) =
        ∑' α : Fin d →₀ ℕ, (u_NN α : ℝ≥0∞) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => NNReal.coe_nonneg _) hu_summable]
      simpa only [ENNReal.ofReal_coe_nnreal] using
        Finsupp.equivFunOnFinite.symm.tsum_eq (fun α => (u_NN α : ℝ≥0∞))
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (heq.symm ▸ hu_le)
  refine ⟨?_, ?_⟩
  · unfold fastLayerEval
    exact analyticOnNhd_tsum_of_summable_bound hU_open hterm_ana hu_summable hterm_bound
  · intro q hqU
    exact ⟨(tsum_of_norm_bounded hu_summable.hasSum
      (fun μ => hterm_bound μ q hqU)).trans hu_real_le,
      hu_summable.of_norm_bounded (fun μ => hterm_bound μ q hqU)⟩


local macro "analyticOnNhd_mixedInputUnit_local" : term => `(fastFalseHelper% analyticOnNhd_mixedInputUnit_local)
local macro "analyticOnNhd_scaled_integral_finDim" : term => `(fastFalseHelper% analyticOnNhd_scaled_integral_finDim)
local macro "norm_iteratedDeriv_exp_zero_div_le_one" : term => `(fastFalseHelper% norm_iteratedDeriv_exp_zero_div_le_one)
local macro "mixedStateComposition_add_const_of_open" : term => `(fastFalseHelper% mixedStateComposition_add_const_of_open)

set_option maxHeartbeats 3200000 in
private theorem fastTaylorFalse_input_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    (Φ : MixedFastChartLibrary S) (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    {U : Set E} (hU_open : IsOpen U)
    (c : E → ℂ) (η : E → ComplexSpace S.ordinaryDimension)
    (amp : E → ComplexSpace (S.left.count + S.right.count)) (Dv : E → ℂ)
    (π_v : E →L[ℂ] ℂ)
    (hca : AnalyticOnNhd ℂ c U) (hηa : AnalyticOnNhd ℂ η U)
    (hamp_ana : ∀ i, AnalyticOnNhd ℂ (fun q => amp q i) U)
    (hDa : AnalyticOnNhd ℂ Dv U)
    (hamp_bound : ∀ q ∈ U, ‖amp q‖ ≤ Φ.amplitude / 2)
    (hD_bound : ∀ q ∈ U, ‖Dv q‖ ≤ 1)
    (hv_bound : ∀ q ∈ U, ‖π_v q‖ < Φ.stateRadius)
    (hx0_dom : ∀ q ∈ U, (c q, (0 : ℂ), η q) ∈
      mixedFastChartDomain S N M (4 * Φ.parameterRadius)) :
    let χ := Φ.chart N M hN hM
    AnalyticOnNhd ℂ (fun q => ∑' μ,
      (π_v q * ∫ s in (0 : ℝ)..1, mixedInputUnit χ.inputLog
        (c q, 0, η q) (π_v q * (s : ℂ)) μ) *
      fastMonomial (amp q) μ * Dv q ^ fastDampingSteps S true μ) U ∧
    ∀ q ∈ U, ‖∑' μ,
      (π_v q * ∫ s in (0 : ℝ)..1, mixedInputUnit χ.inputLog
        (c q, 0, η q) (π_v q * (s : ℂ)) μ) *
      fastMonomial (amp q) μ * Dv q ^ fastDampingSteps S true μ‖ ≤ 2 * Φ.stateRadius ∧
      Summable (fun μ => (π_v q * ∫ s in (0 : ℝ)..1, mixedInputUnit χ.inputLog
        (c q, 0, η q) (π_v q * (s : ℂ)) μ) *
        fastMonomial (amp q) μ * Dv q ^ fastDampingSteps S true μ) := by
  intro χ
  let d := S.left.count + S.right.count
  let R_v : ℝ := 4 * Φ.stateRadius
  have hv_lt : ∀ q ∈ U, ‖π_v q‖ < R_v := fun q hq =>
    (hv_bound q hq).trans (by dsimp [R_v]; linarith [Φ.state_positive])
  have hx0_ana : AnalyticOnNhd ℂ (fun q => (c q, (0 : ℂ), η q)) U :=
    hca.prod (analyticOnNhd_const.prod hηa)
  have hH_ana : ∀ μ, AnalyticOnNhd ℂ
      (fun qw : E × ℂ => χ.inputLog μ ((c qw.1, (0 : ℂ), η qw.1), qw.2))
      (U ×ˢ Metric.ball (0 : ℂ) R_v) := by
    intro μ
    have hmap : AnalyticOnNhd ℂ
        (fun qw : E × ℂ => ((c qw.1, (0 : ℂ), η qw.1), qw.2))
        (U ×ˢ Metric.ball (0 : ℂ) R_v) :=
      (analyticOnNhd_comp_fst hx0_ana).prod (analyticOnNhd_snd_local _)
    exact (χ.input_analytic μ).comp hmap (fun qw hqw =>
      ⟨hx0_dom qw.1 hqw.1, by simpa [Metric.mem_ball, dist_zero_right, R_v] using hqw.2⟩)
  have hUnit_ana : ∀ μ, AnalyticOnNhd ℂ
      (fun qw : E × ℂ => mixedInputUnit χ.inputLog (c qw.1, 0, η qw.1) qw.2 μ)
      (U ×ˢ Metric.ball (0 : ℂ) R_v) :=
    fun μ => analyticOnNhd_mixedInputUnit_local S (fun qw => χ.input_zero _ qw.2) hH_ana μ
  have hInt_ana : ∀ μ, AnalyticOnNhd ℂ (fun q =>
      π_v q * ∫ s in (0 : ℝ)..1, mixedInputUnit χ.inputLog
        (c q, 0, η q) (π_v q * (s : ℂ)) μ) U :=
    fun μ => (π_v.analyticOnNhd U).mul
      (analyticOnNhd_scaled_integral_finDim hU_open π_v hv_lt (hUnit_ana μ))
  -- Construct q-independent summable majorant for the input integral series
  let v_max : ℝ≥0 := ⟨Φ.stateRadius, by positivity [Φ.state_positive]⟩
  let amp4 : ℝ≥0 := ⟨4 * Φ.amplitude, by positivity [Φ.amplitude_positive]⟩
  let w_in : (Fin d →₀ ℕ) → ℝ≥0 := fun α =>
    ⟨χ.inputMajorant (⇑α), (χ.majorants_nonnegative (⇑α)).2⟩
  let u_in : (Fin d →₀ ℕ) → ℝ≥0 := fun α =>
    v_max * (∑ r ∈ Finset.range ((∑ i, α i) + 1), finsuppPowNN w_in r α) * amp4 ^ (∑ i, α i)
  have hu_in_le : (∑' α : Fin d →₀ ℕ, (u_in α : ℝ≥0∞)) ≤ ENNReal.ofReal (2 * Φ.stateRadius) := by
    have hin_le : (∑' α : Fin d →₀ ℕ, ((w_in α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) ≤
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      have h16 : (∑' α : Fin d →₀ ℕ, ((w_in α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) ≤
          ENNReal.ofReal (1 / 16) := by
        refine ennreal_tsum_le_of_real_tsum_le
          (fun α => w_in α * amp4 ^ (∑ i, α i))
          (fun μ => χ.inputMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ)
          (fun μ => mul_nonneg (χ.majorants_nonnegative μ).2
            (pow_nonneg (by linarith [Φ.amplitude_positive]) _))
          χ.input_summable (fun α => ?_) χ.input_small.le
        change χ.inputMajorant (⇑α) * (4 * Φ.amplitude) ^ (∑ i, α i) ≤
          χ.inputMajorant (⇑α) * (4 * Φ.amplitude) ^ additiveFastDegree (⇑α)
        rfl
      calc
        (∑' α : Fin d →₀ ℕ, ((w_in α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) ≤
            ENNReal.ofReal (1 / 16) := h16
        _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal (by norm_num)
        _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_coe_nnreal]
            congr 1
    have hu_le_r : ∀ α : Fin d →₀ ℕ,
        (u_in α : ℝ≥0∞) ≤ (v_max : ℝ≥0∞) *
          ∑' r : ℕ, ((finsuppPowNN w_in r α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞) := by
      intro α
      have heq_u : u_in α = v_max * ∑ r ∈ Finset.range ((∑ i, α i) + 1),
          finsuppPowNN w_in r α * amp4 ^ (∑ i, α i) := by
        simp [u_in, Finset.sum_mul, mul_assoc]
      rw [heq_u, ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum]
      exact mul_le_mul_of_nonneg_left (ENNReal.sum_le_tsum _) zero_le
    have hS_r_le : (∑' r : ℕ, ∑' α : Fin d →₀ ℕ,
        ((finsuppPowNN w_in r α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) ≤ ENNReal.ofReal 2 := by
      calc
        (∑' r : ℕ, ∑' α : Fin d →₀ ℕ,
            ((finsuppPowNN w_in r α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) =
          ∑' r : ℕ, (∑' α : Fin d →₀ ℕ, ((w_in α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) ^ r := by
          congr 1
          funext r
          exact ennreal_tsum_finsuppPowNN w_in amp4 r
        _ ≤ ∑' r : ℕ, (((1 / 2 : ℝ≥0) ^ r : ℝ≥0) : ℝ≥0∞) := by
          refine ENNReal.summable.tsum_le_tsum (fun r => ?_) ENNReal.summable
          rw [ENNReal.coe_pow]
          exact pow_le_pow_left' hin_le r
        _ = ((∑' r : ℕ, (1 / 2 : ℝ≥0) ^ r : ℝ≥0) : ℝ≥0∞) :=
            (ENNReal.coe_tsum summable_nnreal_half_pow).symm
        _ = ENNReal.ofReal 2 := by
          rw [← ENNReal.ofReal_coe_nnreal]
          congr 1
          rw [NNReal.coe_tsum]
          simpa using tsum_geometric_two
    calc
      (∑' α : Fin d →₀ ℕ, (u_in α : ℝ≥0∞)) ≤
          ∑' α : Fin d →₀ ℕ, (v_max : ℝ≥0∞) *
            ∑' r : ℕ, ((finsuppPowNN w_in r α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.summable.tsum_le_tsum hu_le_r ENNReal.summable
      _ = (v_max : ℝ≥0∞) * ∑' α : Fin d →₀ ℕ,
            ∑' r : ℕ, ((finsuppPowNN w_in r α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.tsum_mul_left
      _ = (v_max : ℝ≥0∞) * ∑' r : ℕ, ∑' α : Fin d →₀ ℕ,
            ((finsuppPowNN w_in r α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞) := by
        congr 1
        exact ENNReal.tsum_comm
      _ ≤ (v_max : ℝ≥0∞) * ENNReal.ofReal 2 := mul_le_mul_of_nonneg_left hS_r_le zero_le
      _ = ENNReal.ofReal (2 * Φ.stateRadius) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg v_max)]
        congr 1
        change Φ.stateRadius * 2 = 2 * Φ.stateRadius
        ring
  have hu_in_lt_top : (∑' α : Fin d →₀ ℕ, (u_in α : ℝ≥0∞)) < ⊤ :=
    hu_in_le.trans_lt ENNReal.ofReal_lt_top
  let e_fin : (Fin d → ℕ) ≃ (Fin d →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have hu_in_summable : Summable (fun μ : MixedFastIndex S =>
      (u_in (Finsupp.equivFunOnFinite.symm μ) : ℝ)) :=
    (e_fin.summable_iff (f := fun α => (u_in α : ℝ))).mpr
      (summable_real_of_ennreal_tsum_lt_top u_in hu_in_lt_top)
  have hterm_ana : ∀ μ, AnalyticOnNhd ℂ (fun q =>
      (π_v q * ∫ s in (0 : ℝ)..1,
        mixedInputUnit χ.inputLog
          (c q, 0, η q)
          (π_v q * (s : ℂ)) μ) *
      fastMonomial (amp q) μ *
      (Dv q) ^ fastDampingSteps S true μ) U :=
    fun μ => (hInt_ana μ).mul (analyticOnNhd_fastMonomial_comp hamp_ana μ) |>.mul
      (hDa.pow (fastDampingSteps S true μ))
  have hterm_bound : ∀ μ, ∀ q ∈ U,
      ‖(π_v q * ∫ s in (0 : ℝ)..1,
          mixedInputUnit χ.inputLog
            (c q, 0, η q)
            (π_v q * (s : ℂ)) μ) *
        fastMonomial (amp q) μ *
        (Dv q) ^ fastDampingSteps S true μ‖ ≤
      (u_in (Finsupp.equivFunOnFinite.symm μ) : ℝ) := by
    intro μ q hqU
    let α₀ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
    have hα₀_deg : (∑ i, α₀ i) = additiveFastDegree μ :=
      Finset.sum_congr rfl fun _ _ => rfl
    let C_μ : ℝ := ((∑ r ∈ Finset.range ((∑ i, α₀ i) + 1), finsuppPowNN w_in r α₀ : ℝ≥0) : ℝ)
    have hCμ_nonneg : 0 ≤ C_μ := NNReal.coe_nonneg _
    have hint_le : ‖∫ s in (0 : ℝ)..1,
        mixedInputUnit χ.inputLog
          (c q, 0, η q)
          (π_v q * (s : ℂ)) μ‖ ≤ C_μ := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := C_μ)
        (f := fun s => mixedInputUnit χ.inputLog
          (c q, 0, η q)
          (π_v q * (s : ℂ)) μ) ?_
      · simpa using h
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs_nonneg : 0 ≤ s := hs.1.le
      have hv_s : ‖π_v q * (s : ℂ)‖ < 4 * Φ.stateRadius := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs_nonneg]
        calc
          ‖π_v q‖ * s ≤ ‖π_v q‖ * 1 :=
            mul_le_mul_of_nonneg_left hs.2 (norm_nonneg _)
          _ = ‖π_v q‖ := by rw [mul_one]
          _ < 4 * Φ.stateRadius := hv_lt q hqU
      let x₀ := (c q, (0 : ℂ), η q)
      let P_s : MvPolynomial (Fin d) ℂ :=
        finiteFastPolynomial (additiveFastDegree μ)
          (fun ν_idx => χ.inputLog ν_idx (x₀, π_v q * (s : ℂ)))
      have hPs_le : ∀ α : Fin d →₀ ℕ, ‖P_s.coeff α‖₊ ≤ w_in α := by
        intro α
        change ‖(finiteFastPolynomial (additiveFastDegree μ) _).coeff α‖₊ ≤ w_in α
        rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
        split_ifs with hdeg
        · rw [← NNReal.coe_le_coe, coe_nnnorm]
          exact χ.input_bound (⇑α) x₀ (π_v q * (s : ℂ)) (hx0_dom q hqU) hv_s
        · simp
      have hpow_s := nnnorm_coeff_pow_le_finsuppPowNN P_s w_in hPs_le
      have hunit_eq : mixedInputUnit χ.inputLog x₀ (π_v q * (s : ℂ)) μ =
          ∑ r ∈ Finset.range (additiveFastDegree μ + 1),
            (iteratedDeriv r Complex.exp 0 / (r.factorial : ℂ)) * (P_s ^ r).coeff α₀ := by
        simp [mixedInputUnit, mixedCoefficientAnalytic, χ.input_zero, α₀, P_s,
          MvPolynomial.coeff_C_mul]; rfl
      rw [hunit_eq]
      calc
        ‖∑ r ∈ Finset.range (additiveFastDegree μ + 1),
            (iteratedDeriv r Complex.exp 0 / (r.factorial : ℂ)) * (P_s ^ r).coeff α₀‖ ≤
          ∑ r ∈ Finset.range (additiveFastDegree μ + 1),
            ‖iteratedDeriv r Complex.exp 0 / (r.factorial : ℂ)‖ * ‖(P_s ^ r).coeff α₀‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
          rw [norm_mul]
        _ ≤ ∑ r ∈ Finset.range (additiveFastDegree μ + 1),
            1 * (finsuppPowNN w_in r α₀ : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hexp_r := norm_iteratedDeriv_exp_zero_div_le_one r
          have hp_r : ‖(P_s ^ r).coeff α₀‖ ≤ (finsuppPowNN w_in r α₀ : ℝ) :=
            NNReal.coe_le_coe.mpr (hpow_s r α₀)
          gcongr
        _ = C_μ := by
          dsimp only [C_μ]
          rw [NNReal.coe_sum, hα₀_deg]
          simp
    have hv_le : ‖π_v q‖ ≤ (v_max : ℝ) := (hv_bound q hqU).le
    have hamp_le : ‖amp q‖ ≤ (amp4 : ℝ) := by
      change ‖amp q‖ ≤ 4 * Φ.amplitude
      linarith [hamp_bound q hqU, Φ.amplitude_positive]
    have hmon_le : ‖fastMonomial (amp q) μ‖ ≤ (amp4 : ℝ) ^ additiveFastDegree μ :=
      norm_fastMonomial_le_of_norm_le _ μ (NNReal.coe_nonneg amp4) hamp_le
    have hD_le : ‖(Dv q) ^ fastDampingSteps S true μ‖ ≤ 1 := by
      rw [norm_pow]
      refine pow_le_one₀ (norm_nonneg _) ?_
      exact hD_bound q hqU
    rw [norm_mul, norm_mul, norm_mul]
    calc
      ‖π_v q‖ *
          ‖∫ s in (0 : ℝ)..1,
            mixedInputUnit χ.inputLog
              (c q, 0, η q)
              (π_v q * (s : ℂ)) μ‖ *
          ‖fastMonomial (amp q) μ‖ *
          ‖(Dv q) ^ fastDampingSteps S true μ‖ ≤
        (v_max : ℝ) * C_μ * (amp4 : ℝ) ^ additiveFastDegree μ * 1 := by
        gcongr
      _ = (u_in α₀ : ℝ) := by
        dsimp only [u_in, C_μ]
        rw [mul_one, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow, hα₀_deg]
  have hu_real_le : (∑' μ : MixedFastIndex S,
      (u_in (Finsupp.equivFunOnFinite.symm μ) : ℝ)) ≤ 2 * Φ.stateRadius := by
    have heq : ENNReal.ofReal (∑' μ : MixedFastIndex S,
        (u_in (Finsupp.equivFunOnFinite.symm μ) : ℝ)) =
        ∑' α : Fin d →₀ ℕ, (u_in α : ℝ≥0∞) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => NNReal.coe_nonneg _) hu_in_summable]
      simpa only [ENNReal.ofReal_coe_nnreal] using
        Finsupp.equivFunOnFinite.symm.tsum_eq (fun α => (u_in α : ℝ≥0∞))
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity [Φ.state_positive])).mp (heq.symm ▸ hu_in_le)
  refine ⟨analyticOnNhd_tsum_of_summable_bound hU_open hterm_ana hu_in_summable hterm_bound, ?_⟩
  intro q hqU
  exact ⟨(tsum_of_norm_bounded hu_in_summable.hasSum
    (fun μ => hterm_bound μ q hqU)).trans hu_real_le,
    hu_in_summable.of_norm_bounded (fun μ => hterm_bound μ q hqU)⟩



local macro "analyticOnNhd_fastAmplitudes_coord" : term =>
  `(fastFalseHelper% analyticOnNhd_fastAmplitudes_coord)

set_option maxHeartbeats 3200000 in
private theorem fastTaylorFalse_charge_estimate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    (Φ : MixedFastChartLibrary S) (hdamped : S.damped = true)
    (N M degree : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) (hk : 1 ≤ degree) (hkM : degree ≤ M)
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (c Dv LDv qv : E → ℂ) (pt : E →L[ℂ] MixedCoefficientPoint S)
    (hc : AnalyticOnNhd ℂ c U) (hD : AnalyticOnNhd ℂ Dv U)
    (hLD : AnalyticOnNhd ℂ LDv U) (hq : AnalyticOnNhd ℂ qv U)
    (hamp : ∀ q ∈ U, ‖fastAmplitudes (pt q)‖ ≤ Φ.amplitude / 2)
    (hv : ∀ q ∈ U, ‖(pt q).2.2.1‖ < Φ.stateRadius)
    {ρ₀ ρ₁ B L₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀₁ : ρ₀ < ρ₁) (hB : 0 ≤ B) (hL₀ : 0 ≤ L₀)
    (hDv : ∀ q ∈ U, ‖Dv q‖ ≤ min 1 (2 * ρ₀))
    (hLDv : ∀ q ∈ U, ‖LDv q‖ ≤ L₀) (hqv : ∀ q ∈ U, ‖qv q‖ ≤ 1)
    (hdom : ∀ q ∈ U, ∀ z ∈ Metric.ball (0 : ℂ) ρ₁,
      (c q, z, (pt q).2.2.2) ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    (hconst : ∀ q ∈ U, ∀ z ∈ Metric.ball (0 : ℂ) ρ₁, ∀ μ,
      ‖(Φ.chart N M hN hM).inputConstant μ (c q, z, (pt q).2.2.2)‖ ≤
        B * Φ.amplitude⁻¹ ^ additiveFastDegree μ)
    (hfiber : ∀ q ∈ U, ∀ z ∈ Metric.ball (0 : ℂ) ρ₁, ∀ μ,
      ‖(Φ.chart N M hN hM).fiber degree μ (c q, z, (pt q).2.2.2)‖ ≤
        B * Φ.amplitude⁻¹ ^ additiveFastDegree μ) :
    let χ := Φ.chart N M hN hM
    let G := ∑' μ : MixedFastIndex S, (1 / 2 : ℝ) ^ additiveFastDegree μ
    AnalyticOnNhd ℂ (fun q => fastChargeTerm S χ.graph χ.beta (χ.fiber degree)
      χ.inputLog χ.inputConstant degree (c q) (Dv q) (LDv q) (qv q) (pt q)) U ∧
    ∀ q ∈ U, ‖fastChargeTerm S χ.graph χ.beta (χ.fiber degree)
      χ.inputLog χ.inputConstant degree (c q) (Dv q) (LDv q) (qv q) (pt q)‖ ≤
      Real.exp ((degree : ℝ) * (1 / 4) * L₀) * (2 * B * G) *
        (2 * B * G + 2 * Φ.stateRadius) ^ degree := by
  intro χ G
  let η : E →L[ℂ] ComplexSpace S.ordinaryDimension :=
    (ContinuousLinearMap.snd ℂ _ _).comp
      ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.snd ℂ _ _).comp pt))
  let v : E →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ _ _).comp
      ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.snd ℂ _ _).comp pt))
  let amp : E → ComplexSpace (S.left.count + S.right.count) := fun q => fastAmplitudes (pt q)
  have hη : AnalyticOnNhd ℂ (fun q => η q) U := η.analyticOnNhd U
  have ha : ∀ i, AnalyticOnNhd ℂ (fun q => amp q i) U :=
    analyticOnNhd_fastAmplitudes_coord U pt
  have hρ₁ : 0 < ρ₁ := hρ₀.trans hρ₀₁
  have hx0 : ∀ q ∈ U, (c q, (0 : ℂ), η q) ∈
      mixedFastChartDomain S N M (4 * Φ.parameterRadius) :=
    fun q hq => hdom q hq 0 (Metric.mem_ball_self hρ₁)
  have hD1 : ∀ q ∈ U, ‖Dv q‖ ≤ 1 :=
    fun q hq => (hDv q hq).trans (min_le_left _ _)
  have hgb := fastTaylorFalse_graph_beta Φ N M hN hM hU hne c η amp Dv hc hη ha hD hamp hD1 hx0
  have hf := fastTaylorFalse_detuning_series Φ hdamped N M hN hM false (χ.fiber degree)
    hU hne c η amp Dv hc hη ha hD hamp hρ₀ hρ₀₁ hB hDv hdom
    (χ.fiber_analytic degree hk hkM) hfiber
  have hfc := fastTaylorFalse_detuning_series Φ hdamped N M hN hM true χ.inputConstant
    hU hne c η amp Dv hc hη ha hD hamp hρ₀ hρ₀₁ hB hDv hdom χ.constant_analytic hconst
  have hint := fastTaylorFalse_input_integral Φ N M hN hM hU c η amp Dv v hc hη ha hD hamp hD1 hv hx0
  have hsplit : ∀ q ∈ U, ∀ μ,
      mixedInputDetuningSubstitution S χ.inputLog χ.inputConstant χ.beta
        (c q, 0, η q) (v q) μ =
      mixedDetuningSubstitution S χ.inputConstant χ.beta (c q, 0, η q) μ +
        (v q * ∫ s in (0 : ℝ)..1, mixedInputUnit χ.inputLog
          (c q, 0, η q) (v q * (s : ℂ)) μ) := by
    intro q hq μ
    apply mixedStateComposition_add_const_of_open S
      (χ.beta_support 0 _ (Or.inr (Or.inr rfl))) Metric.isOpen_ball
      (Metric.mem_ball_self hρ₁)
    intro μ' z hz
    unfold mixedInputCoordinate
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hvs : ‖v q * (s : ℂ)‖ < 4 * Φ.stateRadius := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      calc ‖v q‖ * s ≤ ‖v q‖ * 1 := mul_le_mul_of_nonneg_left hs.2 (norm_nonneg _)
        _ < 4 * Φ.stateRadius := by
          change ‖(pt q).2.2.1‖ * 1 < _
          simpa only [mul_one] using (hv q hq).trans (by linarith [Φ.state_positive])
    have heq : (fun μ'' => χ.inputLog μ'' ((c q, z, η q), v q * (s : ℂ))) =
        fun μ'' => χ.inputLog μ'' ((c q, 0, η q), v q * (s : ℂ)) := by
      funext μ''
      exact (χ.scalar_independent μ'' (c q) z 0 (η q) (v q * (s : ℂ))
        (hdom q hq z hz) (hx0 q hq) hvs).2.1
    simp only [mixedInputUnit, heq]
  have hi_eq : ∀ q ∈ U,
      fastLayerEval S true (fun μ => mixedInputDetuningSubstitution S χ.inputLog
        χ.inputConstant χ.beta (c q, 0, η q) (v q) μ) (amp q) (Dv q) =
      fastLayerEval S true (fun μ => mixedDetuningSubstitution S χ.inputConstant χ.beta
        (c q, 0, η q) μ) (amp q) (Dv q) +
      ∑' μ, (v q * ∫ s in (0 : ℝ)..1, mixedInputUnit χ.inputLog
        (c q, 0, η q) (v q * (s : ℂ)) μ) *
        fastMonomial (amp q) μ * Dv q ^ fastDampingSteps S true μ := by
    intro q hq
    unfold fastLayerEval
    simp_rw [hsplit q hq, add_mul]
    exact (hfc.2 q hq).2.tsum_add (hint.2 q hq).2
  have hi : AnalyticOnNhd ℂ (fun q => fastLayerEval S true
      (fun μ => mixedInputDetuningSubstitution S χ.inputLog χ.inputConstant χ.beta
        (c q, 0, η q) (v q) μ) (amp q) (Dv q)) U :=
    AnalyticOnNhd.congr hU (hfc.1.add hint.1) (fun q hq => (hi_eq q hq).symm)
  have hi_bound : ∀ q ∈ U, ‖fastLayerEval S true
      (fun μ => mixedInputDetuningSubstitution S χ.inputLog χ.inputConstant χ.beta
        (c q, 0, η q) (v q) μ) (amp q) (Dv q)‖ ≤ 2 * B * G + 2 * Φ.stateRadius := by
    intro q hq
    rw [hi_eq q hq]
    exact (norm_add_le _ _).trans (add_le_add (hfc.2 q hq).1 (hint.2 q hq).1)
  have hk0 : degree ≠ 0 := by omega
  have hbeta := hgb.2.1
  have hprod := (hq.mul (((analyticOnNhd_const (v := (degree : ℂ))).mul hbeta |>.mul hLD).cexp)).mul hf.1 |>.mul (hi.pow degree)
  refine ⟨?_, ?_⟩
  · simpa [fastChargeTerm, hk0, amp, η, v, ContinuousLinearMap.comp_apply] using hprod
  · intro q hqU
    have hexp : ‖Complex.exp ((degree : ℂ) *
        fastBetaQuotient S (fun μ => χ.beta μ (c q, 0, η q)) (amp q) (Dv q) * LDv q)‖ ≤
        Real.exp ((degree : ℝ) * (1 / 4) * L₀) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc _ ≤ ‖(degree : ℂ) * fastBetaQuotient S
            (fun μ => χ.beta μ (c q, 0, η q)) (amp q) (Dv q) * LDv q‖ :=
          (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ ≤ (degree : ℝ) * (1 / 4) * L₀ := by
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          gcongr
          · exact hgb.2.2 q hqU
          · exact hLDv q hqU
    simp only [fastChargeTerm, if_neg hk0]
    change ‖qv q * Complex.exp ((degree : ℂ) * _ * LDv q) * _ * _ ^ degree‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ 1 * Real.exp ((degree : ℝ) * (1 / 4) * L₀) *
          (2 * B * G) * (2 * B * G + 2 * Φ.stateRadius) ^ degree := by
        gcongr
        · exact hqv q hqU
        · exact hexp
        · exact (hf.2 q hqU).1
        · exact hi_bound q hqU
      _ = _ := by rw [one_mul]


/-- An open regular region with a fixed detuning convergence disk and bounded free arguments. -/
private def fastTaylorFalseRoom {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (ν : ℝ)
    (c₀ : ℂ) (D₀ δ W L₀ : ℝ) :
    Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) :=
  {q | (q.1.2 ∈ (fastChartData A).ordinaryDomain ∧
      (fastPoleRatio g (fastExtension D)).Regular q.1) ∧
    ‖(fastPoleRatio g (fastExtension D)).value q.1 - c₀‖ < δ / (8 * (fastFiberOrder ν : ℝ)) ∧
    ‖(fastPoleRatio g (fastExtension D)).value q.1‖ < 2 * W ∧
    ‖fastSlotAt g q.1.1 .shift trivial‖ < min 1 (D₀ + δ / (4 * (fastFiberOrder ν : ℝ))) ∧
    ‖fastAmplitudes q.2‖ < Φ.amplitude / 2 ∧
    ‖q.2.2.2.1‖ < Φ.stateRadius ∧
    ‖q.2.2.2.2 - complexify S.parameterCenter‖ < Φ.parameterRadius ∧
    ‖fastSlotAt g q.1.1 .charge trivial‖ < 1 ∧
    ‖fastLDValue g q.1.1‖ < L₀}

set_option maxHeartbeats 3200000 in
/-- A common polynomial envelope on a regular neighborhood whose detuning disk retains a fixed pole margin.
Source: `08-mixed.tex:553–570,607–610,646–675,791–815,1024–1032,1299–1303`. -/
private theorem fastTaylorFalse_uniform_room {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ (A₀ B₀ Dcost : ℝ) (e : ℕ), 0 ≤ A₀ ∧ 0 ≤ B₀ ∧ 0 ≤ Dcost ∧
      ∀ (p : ℤ) (W δ : ℝ) (c₀ : ℂ) (D₀ : ℝ), 1 ≤ W → 0 < δ → δ ≤ 1 →
      0 ≤ D₀ → D₀ ≤ 1 / 8 →
      96 * ((fastCutoff κ.cutoff p : ℝ) + 1) ≤ ‖c₀‖ → -‖c₀‖ / 3 ≤ c₀.re →
      mixedChartPoleMargin S (fastFiberOrder ν) (c₀, 0, complexify S.parameterCenter) δ →
      (∀ z : ℂ, ‖z‖ ≤ D₀ → mixedChartPoleFree S (fastFiberOrder ν) c₀ z) →
      (fastTaylorFalseRoom g Φ ν c₀ D₀ δ W L₀).Nonempty →
      let U := fastTaylorFalseRoom g Φ ν c₀ D₀ δ W L₀
      IsOpen U ∧
      AnalyticOnNhd ℂ (fun q => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p q.1 q.2) U ∧
      ∀ q ∈ U, ‖fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p q.1 q.2‖ ≤
        A₀ * (1 + 2 * W + 8 * δ⁻¹) ^ e *
          (B₀ * (1 + 2 * W + 8 * δ⁻¹) ^ e + Dcost) ^ fastFiberOrder ν := by
  classical
  let M := fastFiberOrder ν
  have hM : 1 ≤ M := le_max_right _ _
  obtain ⟨Km, e, hKm, hcoeff⟩ := fastTaylorFalse_meromorphic_coeff Φ M hM
  let G : ℝ := ∑' μ : MixedFastIndex S, (1 / 2 : ℝ) ^ additiveFastDegree μ
  have hG : 0 ≤ G := tsum_nonneg (fun _ => by positivity)
  let B₀ := 2 * Km * G
  let Dcost := 1 + 2 * Φ.stateRadius
  let A₀ := Φ.stateRadius / 16 + Real.exp ((M : ℝ) * (1 / 4) * L₀) * B₀
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hDcost : 0 ≤ Dcost := by dsimp [Dcost]; positivity [Φ.state_positive]
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity [Φ.state_positive]
  refine ⟨A₀, B₀, Dcost, e, hA₀, hB₀, hDcost, ?_⟩
  intro p W δ c₀ D₀ hW hδ hδ1 hD₀ hDsmall hcut hsector hsep hfree hne U
  let E := ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S
  let N := fastCutoff κ.cutoff p
  have hN : 1 ≤ N := Nat.le_add_left 1 _
  let c : E → ℂ := fun q => (fastPoleRatio g (fastExtension D)).value q.1
  let π_pt : E →L[ℂ] MixedCoefficientPoint S := ContinuousLinearMap.snd ℂ _ _
  let π_D : E →L[ℂ] ℂ := (ContinuousLinearMap.proj (fastSlotEquiv g ⟨.shift, trivial⟩)).comp
    ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.fst ℂ _ _))
  let π_q : E →L[ℂ] ℂ := (ContinuousLinearMap.proj (fastSlotEquiv g ⟨.charge, trivial⟩)).comp
    ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.fst ℂ _ _))
  let π_η : E →L[ℂ] ComplexSpace S.ordinaryDimension := (ContinuousLinearMap.snd ℂ _ _).comp
    ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.snd ℂ _ _).comp π_pt))
  let amp : E → ComplexSpace (S.left.count + S.right.count) := fun q => fastAmplitudes q.2
  let LDv : E → ℂ := fun q => fastLDValue g q.1.1
  let Reg : Set E := {q | q.1.2 ∈ (fastChartData A).ordinaryDomain ∧
    (fastPoleRatio g (fastExtension D)).Regular q.1}
  have hReg : IsOpen Reg ∧ AnalyticOnNhd ℂ c Reg := fastTaylorFalse_ratio_domain g
  have ha : ∀ i, AnalyticOnNhd ℂ (fun q => amp q i) (Set.univ : Set E) :=
    analyticOnNhd_fastAmplitudes_coord Set.univ π_pt
  have hLD : AnalyticOnNhd ℂ LDv (Set.univ : Set E) := by
    unfold LDv fastLDValue
    refine Finset.analyticOnNhd_fun_sum Finset.univ fun s _ => ?_
    let π_s : E →L[ℂ] ℂ := (ContinuousLinearMap.proj (fastSlotEquiv g s)).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.fst ℂ _ _))
    exact analyticOnNhd_const.mul (π_s.analyticOnNhd Set.univ)
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    rcases hq with ⟨hr, hmv, hcb, hdb, hab, hvb, hηb, hqb, hLb⟩
    have h0 : Reg ∈ 𝓝 q := hReg.1.mem_nhds hr
    have h1 : {q' : E | ‖c q' - c₀‖ < δ / (8 * (M : ℝ))} ∈ 𝓝 q :=
      (((hReg.2 q hr).continuousAt.sub continuousAt_const).norm).preimage_mem_nhds
        (isOpen_Iio.mem_nhds hmv)
    have h2 : {q' : E | ‖c q'‖ < 2 * W} ∈ 𝓝 q :=
      ((hReg.2 q hr).continuousAt.norm).preimage_mem_nhds (isOpen_Iio.mem_nhds hcb)
    have h3 : {q' : E | ‖π_D q'‖ < min 1 (D₀ + δ / (4 * (M : ℝ)))} ∈ 𝓝 q :=
      (π_D.continuous.continuousAt.norm).preimage_mem_nhds (isOpen_Iio.mem_nhds hdb)
    have hampAt : ContinuousAt amp q := continuousAt_pi.mpr fun i => (ha i q (mem_univ q)).continuousAt
    have h4 : {q' : E | ‖amp q'‖ < Φ.amplitude / 2} ∈ 𝓝 q :=
      hampAt.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hab)
    have hstateAt : ContinuousAt (fun q' : E => q'.2.2.2.1) q := by fun_prop
    have h5 : {q' : E | ‖q'.2.2.2.1‖ < Φ.stateRadius} ∈ 𝓝 q :=
      hstateAt.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hvb)
    have hparamAt : ContinuousAt (fun q' : E => q'.2.2.2.2 - complexify S.parameterCenter) q := by fun_prop
    have h6 : {q' : E | ‖q'.2.2.2.2 - complexify S.parameterCenter‖ < Φ.parameterRadius} ∈ 𝓝 q :=
      hparamAt.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hηb)
    have h7 : {q' : E | ‖π_q q'‖ < 1} ∈ 𝓝 q :=
      π_q.continuous.continuousAt.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hqb)
    have h8 : {q' : E | ‖LDv q'‖ < L₀} ∈ 𝓝 q :=
      (hLD q (mem_univ q)).continuousAt.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hLb)
    exact Filter.inter_mem h0 (Filter.inter_mem h1 (Filter.inter_mem h2 (Filter.inter_mem h3
      (Filter.inter_mem h4 (Filter.inter_mem h5 (Filter.inter_mem h6 (Filter.inter_mem h7 h8)))))))
  have hUR : U ⊆ Reg := fun q hq => hq.1
  have hc : AnalyticOnNhd ℂ c U := hReg.2.mono hUR
  have hamp : ∀ q ∈ U, ‖amp q‖ ≤ Φ.amplitude / 2 := by
    rintro q ⟨_, _, _, _, h, _⟩
    exact h.le
  have hv : ∀ q ∈ U, ‖(π_pt q).2.2.1‖ < Φ.stateRadius := by
    rintro q ⟨_, _, _, _, _, h, _⟩
    exact h
  have hD1 : ∀ q ∈ U, ‖π_D q‖ ≤ 1 := by
    rintro q ⟨_, _, _, h, _⟩
    exact h.le.trans (min_le_left _ _)
  let ρ₀ := D₀ / 2 + δ / (8 * (M : ℝ))
  let ρ₁ := D₀ / 2 + δ / (4 * (M : ℝ))
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hδ8 : 0 < δ / (8 * (M : ℝ)) := div_pos hδ (by positivity)
  have hρ₀ : 0 < ρ₀ := by dsimp [ρ₀]; linarith
  have hρ₀₁ : ρ₀ < ρ₁ := by
    have heq : ρ₁ = ρ₀ + δ / (8 * (M : ℝ)) := by dsimp [ρ₀, ρ₁]; ring
    rw [heq]; linarith
  have h2ρ : 2 * ρ₀ = D₀ + δ / (4 * (M : ℝ)) := by dsimp [ρ₀]; ring
  have hDv : ∀ q ∈ U, ‖π_D q‖ ≤ min 1 (2 * ρ₀) := by
    rintro q ⟨_, _, _, h, _⟩
    change ‖fastSlotAt g q.1.1 .shift trivial‖ ≤ min 1 (2 * ρ₀)
    rw [h2ρ]
    exact h.le
  have hballs : ∀ q ∈ U, ∀ z ∈ Metric.ball (0 : ℂ) ρ₁,
      (c q, z, π_η q) ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius) ∧
      mixedChartPoleMargin S M (c q, z, π_η q) (δ / 8) := by
    intro q hq z hz
    rcases hq with ⟨_, hmv, _, _, _, _, hηb, _⟩
    have hηb' : ‖π_η q - complexify S.parameterCenter‖ < 4 * Φ.parameterRadius := by
      exact hηb.trans (by linarith [Φ.parameter_positive])
    exact fastTaylorFalse_disk_domain S N M hM c₀ (c q) D₀ δ (4 * Φ.parameterRadius)
      hD₀ hDsmall hδ hδ1 hcut hsector hsep hfree hmv.le (π_η q) hηb' z
      (by simpa [Metric.mem_ball, dist_zero_right, ρ₁] using hz)
  let R := 1 + 2 * W + 8 * δ⁻¹
  have hR : 1 ≤ R := by dsimp [R]; linarith [inv_pos.mpr hδ]
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hRp : 1 ≤ R ^ e := one_le_pow₀ hR
  have hBmero : 0 ≤ Km * R ^ e := by positivity
  have hconst : ∀ q ∈ U, ∀ z ∈ Metric.ball (0 : ℂ) ρ₁, ∀ μ,
      ‖(Φ.chart N M hN hM).inputConstant μ (c q, z, π_η q)‖ ≤
      (Km * R ^ e) * Φ.amplitude⁻¹ ^ additiveFastDegree μ := by
    intro q hq z hz
    exact (hcoeff N hN W δ hW hδ hδ1 _ (hballs q hq z hz).1 hq.2.2.1.le
      (hballs q hq z hz).2).1
  have hfiber : ∀ degree : ℕ, 1 ≤ degree → degree ≤ M →
      ∀ q ∈ U, ∀ z ∈ Metric.ball (0 : ℂ) ρ₁, ∀ μ,
      ‖(Φ.chart N M hN hM).fiber degree μ (c q, z, π_η q)‖ ≤
      (Km * R ^ e) * Φ.amplitude⁻¹ ^ additiveFastDegree μ := by
    intro degree hd hdM q hq z hz
    exact (hcoeff N hN W δ hW hδ hδ1 _ (hballs q hq z hz).1 hq.2.2.1.le
      (hballs q hq z hz).2).2 degree hd hdM
  have hbase1 : 1 ≤ B₀ * R ^ e + Dcost := by
    dsimp [Dcost]
    nlinarith [mul_nonneg hB₀ (pow_nonneg hR0 e), Φ.state_positive]
  have henv : Φ.stateRadius / 16 ≤ A₀ * R ^ e * (B₀ * R ^ e + Dcost) ^ M := by
    have hleA : Φ.stateRadius / 16 ≤ A₀ := by
      dsimp [A₀]
      linarith [mul_nonneg (Real.exp_pos ((M : ℝ) * (1 / 4) * L₀)).le hB₀]
    exact hleA.trans ((le_mul_of_one_le_right hA₀ hRp).trans
      (le_mul_of_one_le_right (mul_nonneg hA₀ (pow_nonneg hR0 e)) (one_le_pow₀ hbase1)))
  refine ⟨hU, ?_⟩
  by_cases hn : ∃ degree : ℕ, (degree : ℝ) = ν
  · let degree := hn.choose
    have hdegreeν : (degree : ℝ) = ν := hn.choose_spec
    let χ := Φ.chart N M hN hM
    by_cases hz : degree = 0
    · have hzero : hn.choose = 0 := hz
      have hgraph := fastTaylorFalse_graph_beta Φ N M hN hM hU hne c π_η amp π_D hc
        (π_η.analyticOnNhd U) (fun i => (ha i).mono (subset_univ U)) (π_D.analyticOnNhd U)
        hamp hD1 (fun q hq => (hballs q hq 0 (Metric.mem_ball_self (hρ₀.trans hρ₀₁))).1)
      have heq : (fun q : E => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p q.1 q.2) =
          fun q => fastLayerEval S false (fun μ => χ.graph μ (c q, 0, π_η q)) (amp q) (π_D q) := by
        funext q
        simp [fastBaseValueAt, hn, hzero, fastChargeTerm, χ, N, M, c, amp, π_D, π_η, π_pt,
          ContinuousLinearMap.comp_apply, fastSlotAt] <;> rfl
      rw [heq]
      refine ⟨hgraph.1.1, ?_⟩
      intro q hq
      rw [congrFun heq q]
      exact (hgraph.1.2 q hq).trans henv
    · have hd : 1 ≤ degree := Nat.one_le_iff_ne_zero.mpr hz
      have hdM : degree ≤ M := by
        dsimp [M, fastFiberOrder]
        apply le_max_of_le_left
        rw [← hdegreeν, Nat.ceil_natCast]
      have hLDU : ∀ q ∈ U, ‖LDv q‖ ≤ L₀ := by
        rintro q ⟨_, _, _, _, _, _, _, _, h⟩
        exact h.le
      have hqU : ∀ q ∈ U, ‖π_q q‖ ≤ 1 := by
        rintro q ⟨_, _, _, _, _, _, _, h, _⟩
        exact h.le
      have hcharge := fastTaylorFalse_charge_estimate Φ κ.damped N M degree hN hM hd hdM hU hne
        c π_D LDv π_q π_pt hc (π_D.analyticOnNhd U) (hLD.mono (subset_univ U))
        (π_q.analyticOnNhd U) hamp hv hρ₀ hρ₀₁ hBmero hL₀ hDv hLDU hqU
        (fun q hq z hz => (hballs q hq z hz).1) hconst (hfiber degree hd hdM)
      have heq : (fun q : E => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p q.1 q.2) =
          fun q => fastChargeTerm S χ.graph χ.beta (χ.fiber degree) χ.inputLog χ.inputConstant degree
            (c q) (π_D q) (LDv q) (π_q q) (π_pt q) := by
        funext q
        simp [fastBaseValueAt, hn, degree, χ, N, M, c, π_D, LDv, π_q, π_pt,
          ContinuousLinearMap.comp_apply, fastSlotAt] <;> rfl
      rw [heq]
      refine ⟨hcharge.1, ?_⟩
      intro q hq
      rw [congrFun heq q]
      have hb := hcharge.2 q hq
      have hprod : 2 * (Km * R ^ e) * G = B₀ * R ^ e := by dsimp [B₀]; ring
      change ‖fastChargeTerm S χ.graph χ.beta (χ.fiber degree) χ.inputLog χ.inputConstant degree
        (c q) (π_D q) (LDv q) (π_q q) (π_pt q)‖ ≤ _ at hb
      rw [hprod] at hb
      have hdm : (degree : ℝ) ≤ M := by exact_mod_cast hdM
      have hexp : Real.exp ((degree : ℝ) * (1 / 4) * L₀) ≤
          Real.exp ((M : ℝ) * (1 / 4) * L₀) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      have hfactor : Real.exp ((degree : ℝ) * (1 / 4) * L₀) * (B₀ * R ^ e) ≤ A₀ * R ^ e := by
        calc
          _ = (Real.exp ((degree : ℝ) * (1 / 4) * L₀) * B₀) * R ^ e := by ring
          _ ≤ (Real.exp ((M : ℝ) * (1 / 4) * L₀) * B₀) * R ^ e :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hB₀) (pow_nonneg hR0 e)
          _ ≤ A₀ * R ^ e := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hR0 e)
            dsimp [A₀]
            linarith [Φ.state_positive]
      have hpowers : (B₀ * R ^ e + 2 * Φ.stateRadius) ^ degree ≤
          (B₀ * R ^ e + Dcost) ^ M :=
        (pow_le_pow_left₀ (by positivity [Φ.state_positive])
          (by dsimp [Dcost]; linarith) degree).trans (pow_le_pow_right₀ hbase1 hdM)
      exact hb.trans (mul_le_mul hfactor hpowers (pow_nonneg (by positivity [Φ.state_positive]) _)
        (mul_nonneg hA₀ (pow_nonneg hR0 e)))
  · have heq : (fun q : E => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p q.1 q.2) =
        fun _ => (0 : ℂ) := by funext q; simp [fastBaseValueAt, hn]
    rw [heq]
    refine ⟨analyticOnNhd_const, ?_⟩
    intro q hq
    rw [congrFun heq q, norm_zero]
    positivity


set_option maxHeartbeats 3200000 in
/-- A common radius controls the early-coordinate and clock perturbations in the quantitative regular room.
Source: `08-mixed.tex:105–127,646–675,1130–1135,1170–1175,1299–1303`. -/
private theorem fastTaylorFalse_polydisc_room {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (W δ : ℝ), 1 ≤ W → 0 < δ → δ ≤ 1 →
      ∀ y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
      ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ ≤ 3 / 2 * κ.amplitude →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ ≤ 3 / 2 * κ.state →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 - complexify S.parameterCenter‖ ≤ 3 / 2 * κ.parameter →
      (∀ t, ‖y.1 t‖ ≤ 3 / 2 * κ.slot) →
      (fastPoleRatio g (fastExtension D)).Regular y →
      ‖(fastPoleRatio g (fastExtension D)).value y‖ ≤ W →
      ∀ (early : Fin (Fintype.card (FastSlotIndex g)) → Prop) [DecidablePred early],
      ¬ early (fastPoleRatio g (fastExtension D)).inverseSlot →
      ∀ x : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      x.2 = y.2 → (∀ t, ‖x.1 t - y.1 t‖ ≤ c * δ / W) →
      ∀ v : (ℂ × ℂ) × MixedCoefficientPoint S, ‖v‖ < c * δ / W →
      ((fastSlotShift g (fastOmega S : ℝ) ν v.1 (fun t => if early t then x.1 t else y.1 t), y.2),
        fastCoefficientPoint (fastChartData A) y.2 + v.2) ∈
      fastTaylorFalseRoom g Φ ν ((fastPoleRatio g (fastExtension D)).value y)
        ‖fastSlotAt g y.1 .shift trivial‖ δ W
        (1 + 2 * κ.slot * (Fintype.card (FastSlotIndex g) : ℝ)) := by
  classical
  let M := fastFiberOrder ν
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast (le_max_right ⌈ν⌉₊ 1)
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hM
  let Bclock := 1 + |fastChargeWeight ν| + |(fastOmega S : ℝ)|
  let T := 1 + (5 + 2 * (|fastChargeWeight ν| + |(fastOmega S : ℝ)|))
  have hBclock : 0 < Bclock := by dsimp [Bclock]; positivity
  have hT1 : 1 ≤ T := by dsimp [T]; linarith [abs_nonneg (fastChargeWeight ν), abs_nonneg (fastOmega S : ℝ)]
  have hT : 0 < T := zero_lt_one.trans_le hT1
  let s := min 1 (min κ.slot (min Bclock⁻¹ (min (κ.amplitude / 8) (min (κ.state / 8) (κ.parameter / 8)))))
  have hs : 0 < s := by dsimp [s]; positivity [κ.slot_pos, κ.amplitude_pos, κ.state_pos, κ.parameter_pos]
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsrest : s ≤ min κ.slot (min Bclock⁻¹ (min (κ.amplitude / 8) (min (κ.state / 8) (κ.parameter / 8)))) := min_le_right _ _
  have hsslot : s ≤ κ.slot := hsrest.trans (min_le_left _ _)
  have hsrest2 : s ≤ min Bclock⁻¹ (min (κ.amplitude / 8) (min (κ.state / 8) (κ.parameter / 8))) := hsrest.trans (min_le_right _ _)
  have hsclock : s ≤ Bclock⁻¹ := hsrest2.trans (min_le_left _ _)
  have hsrest3 : s ≤ min (κ.amplitude / 8) (min (κ.state / 8) (κ.parameter / 8)) := hsrest2.trans (min_le_right _ _)
  have hsamp : s ≤ κ.amplitude / 8 := hsrest3.trans (min_le_left _ _)
  have hsrest4 : s ≤ min (κ.state / 8) (κ.parameter / 8) := hsrest3.trans (min_le_right _ _)
  have hsstate : s ≤ κ.state / 8 := hsrest4.trans (min_le_left _ _)
  have hsparam : s ≤ κ.parameter / 8 := hsrest4.trans (min_le_right _ _)
  let c := s / (16 * (M : ℝ) * T)
  have hc : 0 < c := by dsimp [c]; positivity
  have hden1 : 1 ≤ 16 * (M : ℝ) * T := by nlinarith
  have hcs : c ≤ s := div_le_self hs.le hden1
  have hcslot : c ≤ κ.slot / (4 * T) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * T)).mpr
    have heq : c * (4 * T) = s / (4 * (M : ℝ)) := by
      dsimp [c]
      field_simp [hMpos.ne', hT.ne']
      <;> ring
    rw [heq]
    exact (div_le_self hs.le (by linarith : (1 : ℝ) ≤ 4 * M)).trans hsslot
  refine ⟨c, hc, ?_⟩
  intro W δ hW hδ hδ1 y hOrd hAmp hState hParam hSlots hReg hCW early _ hlate x hxOrd hxSlots v hv
  let r := c * δ / W
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  have hr : 0 < r := div_pos (mul_pos hc hδ) hWpos
  have hrc : r ≤ c := by
    dsimp [r]
    exact (div_le_iff₀ hWpos).mpr (mul_le_mul_of_nonneg_left (hδ1.trans hW) hc.le)
  have hrs : r ≤ s := hrc.trans hcs
  have hrslot : r ≤ κ.slot / (4 * T) := hrc.trans hcslot
  have hrclock : r ≤ Bclock⁻¹ := hrs.trans hsclock
  have hramp : r ≤ κ.amplitude / 8 := hrs.trans hsamp
  have hrstate : r ≤ κ.state / 8 := hrs.trans hsstate
  have hrparam : r ≤ κ.parameter / 8 := hrs.trans hsparam
  have hδ16 : 0 < δ / (16 * (M : ℝ)) := div_pos hδ (by positivity)
  have hδ8 : 0 < δ / (8 * (M : ℝ)) := div_pos hδ (by positivity)
  have hδrel : δ / (8 * (M : ℝ)) = 2 * (δ / (16 * (M : ℝ))) := by ring
  have hδrel4 : δ / (4 * (M : ℝ)) = 4 * (δ / (16 * (M : ℝ))) := by ring
  have hTr : T * r = (s / W) * (δ / (16 * (M : ℝ))) := by
    dsimp [r, c]
    field_simp [hMpos.ne', hT.ne', hWpos.ne']
    <;> ring
  have hTr_bound : T * r ≤ δ / (16 * (M : ℝ)) := by
    rw [hTr]
    exact mul_le_of_le_one_left hδ16.le ((div_le_one hWpos).mpr (hs1.trans hW))
  have hratio_bound : W * (T * r) / κ.slot ≤ δ / (16 * (M : ℝ)) := by
    have heq : W * (T * r) / κ.slot = (s / κ.slot) * (δ / (16 * (M : ℝ))) := by
      rw [hTr]
      field_simp [hMpos.ne', hT.ne', hWpos.ne', κ.slot_pos.ne']
      <;> ring
    rw [heq]
    exact mul_le_of_le_one_left hδ16.le ((div_le_one κ.slot_pos).mpr hsslot)
  let z : Fin (Fintype.card (FastSlotIndex g)) → ℂ := fun t => if early t then x.1 t else y.1 t
  have hzy : ‖z - y.1‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro t
    by_cases ht : early t
    · simpa [z, ht] using hxSlots t
    · simp [z, ht, hr.le]
  have hinv : z (fastPoleRatio g (fastExtension D)).inverseSlot =
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot := by simp [z, hlate]
  have hvclock : ‖v.1‖ ≤ r := (norm_fst_le v).trans hv.le
  have hshift := fastTaylorFalse_shifted_slots g Φ κ ν r hr.le hrslot hrclock y.1 z hSlots hzy v.1 hvclock
  let z' := fastSlotShift g (fastOmega S : ℝ) ν v.1 z
  have hΔ : ‖z' - y.1‖ ≤ T * r := hshift.1
  have hz' : ∀ t, ‖z' t‖ < 2 * κ.slot := hshift.2.1
  have hinv' : z' (fastPoleRatio g (fastExtension D)).inverseSlot =
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot := hshift.2.2.trans hinv
  have hy2 : ∀ t, ‖y.1 t‖ ≤ 2 * κ.slot := fun t => (hSlots t).trans (by linarith [κ.slot_pos])
  have hratio := fastTaylorFalse_ratio_motion g Φ κ y.1 z' y.2 hy2 (fun t => (hz' t).le) hinv' hReg
  let c₀ := (fastPoleRatio g (fastExtension D)).value y
  let c' := (fastPoleRatio g (fastExtension D)).value (z', y.2)
  have hcmove : ‖c' - c₀‖ ≤ δ / (16 * (M : ℝ)) := by
    calc
      ‖c' - c₀‖ ≤ ‖c₀‖ * ‖z' - y.1‖ / κ.slot := hratio.2
      _ ≤ W * (T * r) / κ.slot := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul hCW hΔ (norm_nonneg _) hWpos.le) κ.slot_pos.le
      _ ≤ δ / (16 * (M : ℝ)) := hratio_bound
  have hcmove' : ‖c' - c₀‖ < δ / (8 * (M : ℝ)) := by rw [hδrel]; linarith
  have hδ8small : δ / (8 * (M : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * (M : ℝ))).mpr
    nlinarith
  have hcsize : ‖c'‖ < 2 * W := by
    have htri : ‖c'‖ ≤ ‖c' - c₀‖ + ‖c₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (c' - c₀) c₀
    linarith
  have hDdiff : ‖fastSlotAt g z' .shift trivial - fastSlotAt g y.1 .shift trivial‖ ≤ T * r :=
    (norm_le_pi_norm (z' - y.1) (fastSlotEquiv g ⟨.shift, trivial⟩)).trans hΔ
  have hDtri : ‖fastSlotAt g z' .shift trivial‖ ≤
      ‖fastSlotAt g y.1 .shift trivial‖ +
        ‖fastSlotAt g z' .shift trivial - fastSlotAt g y.1 .shift trivial‖ := by
    have ht := norm_add_le (fastSlotAt g z' .shift trivial - fastSlotAt g y.1 .shift trivial)
      (fastSlotAt g y.1 .shift trivial)
    rw [sub_add_cancel] at ht
    simpa only [add_comm] using ht
  have hDb : ‖fastSlotAt g z' .shift trivial‖ < min 1
      (‖fastSlotAt g y.1 .shift trivial‖ + δ / (4 * (M : ℝ))) := by
    apply lt_min
    · have hh := hz' (fastSlotEquiv g ⟨.shift, trivial⟩)
      change ‖fastSlotAt g z' .shift trivial‖ < 2 * κ.slot at hh
      linarith [κ.slot_le]
    · rw [hδrel4]
      linarith
  let pt := fastCoefficientPoint (fastChartData A) y.2
  let pt' := pt + v.2
  have hfa : ∀ u : MixedCoefficientPoint S, ‖fastAmplitudes u‖ ≤ ‖u‖ := by
    intro u
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [fastAmplitudes, Fin.append_left]
      exact (norm_le_pi_norm u.1 j).trans (norm_fst_le u)
    · intro j
      simp only [fastAmplitudes, Fin.append_right]
      exact (norm_le_pi_norm u.2.1 j).trans ((norm_fst_le u.2).trans (norm_snd_le u))
  have hfa_add : fastAmplitudes pt' = fastAmplitudes pt + fastAmplitudes v.2 := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> simp [pt', fastAmplitudes, Fin.append_left, Fin.append_right]
  have hAmpb : ‖fastAmplitudes pt'‖ < Φ.amplitude / 2 := by
    have hpert := hfa v.2 |>.trans (norm_snd_le v)
    have htri : ‖fastAmplitudes pt'‖ ≤ ‖fastAmplitudes pt‖ + ‖fastAmplitudes v.2‖ := by
      rw [hfa_add]
      exact norm_add_le _ _
    have hsmall : ‖v‖ < κ.amplitude / 8 := hv.trans_le hramp
    change ‖fastAmplitudes pt‖ ≤ 3 / 2 * κ.amplitude at hAmp
    linarith [κ.amplitude_le, κ.amplitude_pos]
  have hstatePert : ‖v.2.2.2.1‖ ≤ ‖v‖ :=
    (norm_fst_le v.2.2.2).trans ((norm_snd_le v.2.2).trans ((norm_snd_le v.2).trans (norm_snd_le v)))
  have hstateb : ‖pt'.2.2.1‖ < Φ.stateRadius := by
    have htri : ‖pt'.2.2.1‖ ≤ ‖pt.2.2.1‖ + ‖v.2.2.2.1‖ := norm_add_le _ _
    have hsmall : ‖v‖ < κ.state / 8 := hv.trans_le hrstate
    change ‖pt.2.2.1‖ ≤ 3 / 2 * κ.state at hState
    linarith [κ.state_le, κ.state_pos]
  have hparamPert : ‖v.2.2.2.2‖ ≤ ‖v‖ :=
    (norm_snd_le v.2.2.2).trans ((norm_snd_le v.2.2).trans ((norm_snd_le v.2).trans (norm_snd_le v)))
  have hparamb : ‖pt'.2.2.2 - complexify S.parameterCenter‖ < Φ.parameterRadius := by
    have heq : pt'.2.2.2 - complexify S.parameterCenter =
        (pt.2.2.2 - complexify S.parameterCenter) + v.2.2.2.2 := by
      change (pt.2.2.2 + v.2.2.2.2) - complexify S.parameterCenter = _
      abel
    have htri : ‖pt'.2.2.2 - complexify S.parameterCenter‖ ≤
        ‖pt.2.2.2 - complexify S.parameterCenter‖ + ‖v.2.2.2.2‖ := by
      rw [heq]
      exact norm_add_le _ _
    have hsmall : ‖v‖ < κ.parameter / 8 := hv.trans_le hrparam
    change ‖pt.2.2.2 - complexify S.parameterCenter‖ ≤ 3 / 2 * κ.parameter at hParam
    linarith [κ.parameter_le, κ.parameter_pos]
  have hcharge : ‖fastSlotAt g z' .charge trivial‖ < 1 := by
    have hh := hz' (fastSlotEquiv g ⟨.charge, trivial⟩)
    change ‖fastSlotAt g z' .charge trivial‖ < 2 * κ.slot at hh
    linarith [κ.slot_le]
  have hLD : ‖fastLDValue g z'‖ < 1 + 2 * κ.slot * (Fintype.card (FastSlotIndex g) : ℝ) := by
    have hb : ‖fastLDValue g z'‖ ≤ (Fintype.card (FastSlotIndex g) : ℝ) * (2 * κ.slot) := by
      unfold fastLDValue
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ s : FastSlotIndex g, 2 * κ.slot := by
          refine Finset.sum_le_sum fun s _ => ?_
          cases s.1 <;> simp only [zero_mul, one_mul, norm_zero] <;>
            first | exact (hz' _).le | positivity [κ.slot_pos]
        _ = _ := by simp
    linarith
  have hOrd' : y.2 ∈ (fastChartData A).ordinaryDomain :=
    κ.ball_inside ((Metric.closedBall_subset_ball (by linarith [κ.radius_pos])).trans (subset_refl _) hOrd)
  exact ⟨⟨hOrd', hratio.1⟩, hcmove', hcsize, hDb, hAmpb, hstateb, hparamb, hcharge, hLD⟩


end FastTaylorEstimates

set_option maxHeartbeats 800000 in
/-- Before the bin transition, on the meromorphic bands, the Taylor coefficients in the extracted small arguments of
the presentation value are bounded by `M₀ W^{N₀} δ^{-N₀}`, uniformly in the bin, at points of the `3/2` box whose
retained ratio is regular, at least `3/2` times the cutoff margin, in the sector `Re ≥ -‖·‖/3`, of modulus at most `W`, and
`δ`-separated from the chart poles of the fiber order, with a pole-free detuning disk of the radius of the damping
argument. Source: `08-mixed.tex:553–570,607–610,646–675,1299–1303`. -/
theorem fastValue_false_smallTaylorCoeff_bound {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ)
    (hj : j ≤ g.ratioNode.val) (β : Fin (Fintype.card (FastSlotIndex g)) → ℕ)
    (hβ : ∀ t, β t ≠ 0 → (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t) :
    ∃ (M₀ : ℝ) (N₀ : ℕ), 0 ≤ M₀ ∧ ∀ (p : ℤ) (W δ : ℝ), 1 ≤ W → 0 < δ → δ ≤ 1 →
      ∀ y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
      ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ ≤ 3 / 2 * κ.amplitude →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ ≤ 3 / 2 * κ.state →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 - complexify S.parameterCenter‖ ≤
        3 / 2 * κ.parameter →
      (∀ t, ‖y.1 t‖ ≤ 3 / 2 * κ.slot) →
      (∀ t, (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t → y.1 t = 0) →
      (fastPoleRatio g (fastExtension D)).Regular y →
      96 * ((fastCutoff κ.cutoff p : ℝ) + 1) ≤ ‖(fastPoleRatio g (fastExtension D)).value y‖ →
      -‖(fastPoleRatio g (fastExtension D)).value y‖ / 3 ≤ ((fastPoleRatio g (fastExtension D)).value y).re →
      ‖(fastPoleRatio g (fastExtension D)).value y‖ ≤ W →
      (∀ (μ : MixedFastIndex S) (l : ℤ), l ≠ 0 → l.natAbs ≤ fastFiberOrder ν →
        δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * ((fastPoleRatio g (fastExtension D)).value y - 0)‖) →
      (∀ z : ℂ, ‖z‖ ≤ ‖fastSlotAt g y.1 .shift trivial‖ →
        mixedChartPoleFree S (fastFiberOrder ν) ((fastPoleRatio g (fastExtension D)).value y) z) →
      ‖smallTaylorCoeff (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p) y β‖ ≤
        M₀ * W ^ N₀ * δ⁻¹ ^ N₀ := by
  classical
  let X := (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n
  let Vclock := (ℂ × ℂ) × MixedCoefficientPoint S
  let M := fastFiberOrder ν
  let L₀ := 1 + 2 * κ.slot * (Fintype.card (FastSlotIndex g) : ℝ)
  have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; positivity [κ.slot_pos]
  obtain ⟨c, hc, hbox⟩ := fastTaylorFalse_polydisc_room g Φ κ ν
  obtain ⟨A₀, B₀, Dcost, e, hA₀, hB₀, hDcost, hroom⟩ := fastTaylorFalse_uniform_room g Φ κ ν L₀ hL₀
  obtain ⟨K₀, hK₀, hCauchy⟩ := fastTaylorFalse_jointCauchy C word
  let qorder := word.length + ∑ t, β t
  obtain ⟨M₀, hM₀, hcost⟩ := fastTaylorFalse_absorb K₀ A₀ B₀ Dcost c hK₀ hA₀ hB₀ hDcost hc e M qorder
  refine ⟨M₀, e * (M + 1) + qorder, hM₀, ?_⟩
  intro p W δ hW hδ hδ1 y hOrd hAmp hState hParam hSlots hEarly hReg hcut hsector hCW hsep hfree
  let r := c * δ / W
  have hr : 0 < r := div_pos (mul_pos hc hδ) (zero_lt_one.trans_le hW)
  let early := (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j
  let decEarly : DecidablePred early := fun t => Classical.propDecidable (early t)
  letI : DecidablePred early := decEarly
  have hlate : ¬ early (fastPoleRatio g (fastExtension D)).inverseSlot := by
    intro ht
    change flagFirstIndex
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent
        (fastPoleRatio g (fastExtension D)).inverseSlot) < j at ht
    have hh := fastPreChart_pole_inverse_late g ν hν
    omega
  let freeze : X → X := fun x => ((fun t => if early t then x.1 t else y.1 t), x.2)
  have hfreeze_y : freeze y = y := by
    apply Prod.ext
    · funext t
      simp [freeze]
    · rfl
  let U := fastTaylorFalseRoom g Φ ν ((fastPoleRatio g (fastExtension D)).value y)
    ‖fastSlotAt g y.1 .shift trivial‖ δ W L₀
  have hbox' := @hbox W δ hW hδ hδ1 y hOrd hAmp hState hParam hSlots hReg hCW early decEarly hlate
  have hzeroShift : fastSlotShift g (fastOmega S : ℝ) ν (0 : ℂ × ℂ) y.1 = y.1 := by
    funext t
    cases h : ((fastSlotEquiv g).symm t).1 <;> simp [fastSlotShift, h, fastClockShift]
  have hcenter : (y, fastCoefficientPoint (fastChartData A) y.2) ∈ U := by
    have hh := hbox' y rfl (fun t => by simpa using hr.le) (0 : Vclock) (by simpa using hr)
    simpa [hzeroShift] using hh
  have hDsmall : ‖fastSlotAt g y.1 .shift trivial‖ ≤ 1 / 8 := by
    have hh := hSlots (fastSlotEquiv g ⟨.shift, trivial⟩)
    change ‖fastSlotAt g y.1 .shift trivial‖ ≤ 3 / 2 * κ.slot at hh
    linarith [κ.slot_le]
  have hF := hroom p W δ ((fastPoleRatio g (fastExtension D)).value y)
    ‖fastSlotAt g y.1 .shift trivial‖ hW hδ hδ1 (norm_nonneg _) hDsmall hcut hsector hsep hfree
    ⟨(y, fastCoefficientPoint (fastChartData A) y.2), hcenter⟩
  let V : Set (X × Vclock) := {q | q.1.2 ∈ (fastChartData A).ordinaryDomain ∧
    ((fastSlotShift g (fastOmega S : ℝ) ν q.2.1 q.1.1, q.1.2),
      fastCoefficientPoint (fastChartData A) q.1.2 + q.2.2) ∈ U}
  have hV : IsOpen V ∧ AnalyticOnNhd ℂ
      (fun q : X × Vclock => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p q.1 q.2) V :=
    analyticOnNhd_fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p hF.1 hF.2.1
  have hfreezeAna : ∀ x : X, AnalyticAt ℂ freeze x := by
    intro x
    have hslot : AnalyticAt ℂ (fun x' : X => fun t => if early t then x'.1 t else y.1 t) x := by
      apply analyticAt_pi_iff.mpr
      intro t
      by_cases ht : early t
      · simp only [ht, ite_true]
        exact ((ContinuousLinearMap.proj t).comp
          (ContinuousLinearMap.fst ℂ (Fin (Fintype.card (FastSlotIndex g)) → ℂ) (ComplexSpace n))).analyticAt x
      · simp only [ht, ite_false]
        exact analyticAt_const
    exact hslot.prod analyticAt_snd
  let Ψ : X × Vclock → X × Vclock := fun q => (freeze q.1, q.2)
  have hΨ : ∀ q : X × Vclock, AnalyticAt ℂ Ψ q := by
    intro q
    have hp1 : AnalyticAt ℂ (fun r : X × Vclock => r.1) q := analyticAt_fst
    have hp2 : AnalyticAt ℂ (fun r : X × Vclock => r.2) q := analyticAt_snd
    exact ((hfreezeAna q.1).comp hp1).prod hp2
  have hΨcont : Continuous Ψ := continuous_iff_continuousAt.mpr fun q => (hΨ q).continuousAt
  let Vf := Ψ ⁻¹' V
  have hVf : IsOpen Vf := hV.1.preimage hΨcont
  let f : X × Vclock → ℂ := fun q => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (freeze q.1) q.2
  have hf : AnalyticOnNhd ℂ f Vf := by
    intro q hq
    have ht : AnalyticAt ℂ
        (fun r : X × Vclock => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p r.1 r.2)
        (Ψ q) := hV.2 (Ψ q) hq
    exact ht.comp (hΨ q)
  let R := 1 + 2 * W + 8 * δ⁻¹
  let Bnd := A₀ * R ^ e * (B₀ * R ^ e + Dcost) ^ M
  have hboxBound : ∀ x : X, x.2 = y.2 → (∀ t, ‖x.1 t - y.1 t‖ ≤ r) →
      ∀ v : Vclock, ‖v‖ < r → (x, v) ∈ Vf ∧ ‖f (x, v)‖ ≤ Bnd := by
    intro x hxOrd hxSlots v hv
    have hh := hbox' x hxOrd hxSlots v hv
    have hm : ((fastSlotShift g (fastOmega S : ℝ) ν v.1 (freeze x).1, (freeze x).2),
        fastCoefficientPoint (fastChartData A) (freeze x).2 + v.2) ∈ U := by
      simpa only [freeze, hxOrd] using hh
    have ho : (freeze x).2 ∈ (fastChartData A).ordinaryDomain := by
      simpa only [freeze, hxOrd] using hcenter.1.1
    refine ⟨⟨ho, hm⟩, ?_⟩
    dsimp only [f, fastValueShift]
    exact hF.2.2
      ((fastSlotShift g (fastOmega S : ℝ) ν v.1 (freeze x).1, (freeze x).2),
        fastCoefficientPoint (fastChartData A) (freeze x).2 + v.2) hm
  have hcoef := hCauchy (Fintype.card (FastSlotIndex g)) n f Vf hVf hf y r Bnd hr hboxBound β
  have hcenterV : (y, (0 : Vclock)) ∈ V := by
    have hh := (hboxBound y rfl (fun t => by simpa using hr.le) 0 (by simpa using hr)).1
    change (freeze y, (0 : Vclock)) ∈ V at hh
    simpa only [hfreeze_y] using hh
  have hparam := analyticOnNhd_mixedOutputJet_param C word hV.1 hV.2
  have hValueAna : AnalyticAt ℂ
      (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p) y := by
    have hmap : AnalyticAt ℂ (fun x : X => (x, (0 : Vclock))) y :=
      analyticAt_id.prod analyticAt_const
    exact (hparam (y, 0) hcenterV).comp (f := fun x : X => (x, (0 : Vclock))) hmap
  change ‖smallTaylorCoeff (fun x => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p
    (freeze x)) y β‖ ≤ K₀ * Bnd / r ^ qorder at hcoef
  have heq := @fastTaylorFalse_coeff_freeze (Fintype.card (FastSlotIndex g)) n early decEarly
    (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p) y β hβ hValueAna
  change smallTaylorCoeff (fun x => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p
    (freeze x)) y β = _ at heq
  rw [heq] at hcoef
  refine hcoef.trans ?_
  simpa only [Bnd, R, r, mul_assoc] using hcost W δ hW hδ hδ1

end Hilbert16.MixedLayers
