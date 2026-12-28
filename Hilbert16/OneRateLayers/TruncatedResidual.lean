import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChargeVanishingBound
import Hilbert16.OneRateLayers.Pending.ProfileScaling
import Hilbert16.OneRateLayers.Pending.ProfileStripBound
import Hilbert16.OneRateLayers.Pending.SliceCoefficient
import Hilbert16.OneRateLayers.Pending.SliceTaylor
import Hilbert16.OneRateLayers.Pending.TruncatedResidualAnalytic
import Hilbert16.OneRateLayers.ReducedSystemDefs
import Hilbert16.OneRateLayers.ResidualCoefficients
import Hilbert16.OneRateLayers.ResidualTerms
/-!
# The truncated residual on the layer trajectory

The retained formal coefficients of the truncated residual vanish below the
truncation order. Cauchy's estimate in the inverse clock on the dummy disk
bounds the terms of high inverse-clock degree geometrically; each retained
slice vanishes to order `K + 1` in both charge directions, so at the actual
layers it is of the next charge.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The truncated residual on the layer trajectory is of the next charge plus a
geometrically small term in the truncation order.
Source: `07-regular.tex:305–321,334–361`. -/
theorem layerTruncatedResidual_bound {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (hB : B.amplitude ≤ layerChargeAmplitude N) (K : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ ∀ (q D : ℂ), 0 ≤ D.re → D.re ≤ q.re →
      ∀ w ∈ layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius,
      ∀ x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter (2 * N.timeRadius)
        (2 * N.stateRadius) (2 * N.parameterRadius),
      ∀ J : ℕ, ‖q⁻¹‖ * (J + 1) ≤ δ →
        ‖layerTruncatedResidual N K J x (layerFastProfile S q D w) q⁻¹‖ ≤
          C * (‖Complex.exp (-q)‖ ^ (K + 1) + (1 / 2 : ℝ) ^ J) := by
  obtain ⟨δ, M, hδ, hG⟩ := layerTruncatedResidual_analytic_bounded B hB K
  refine ⟨δ, 4 * max M 0, hδ, ?_⟩
  intro q D hD0 hD1 w hw x hx J hJ
  obtain ⟨han, hbd⟩ := hG J x hx
  have hA := B.amplitude_positive
  set r : ℝ := 2 * δ / ((J : ℝ) + 1) with hrdef
  have hr : 0 < r := by positivity
  set g : ComplexSpace (layerFastDimension S) × ℂ → ℂ :=
    fun Z => layerTruncatedResidual N K J x Z.1 Z.2 with hgdef
  have hM : ∀ Z ∈ Metric.ball (0 : ComplexSpace (layerFastDimension S)) (4 * B.amplitude) ×ˢ
      Metric.ball (0 : ℂ) r, ‖g Z‖ ≤ M := fun Z hZ =>
    hbd Z.1 Z.2 (mem_ball_zero_iff.mp hZ.1) (mem_ball_zero_iff.mp hZ.2)
  obtain ⟨hsa, hsb, hsr⟩ := slice_taylor_bounds hr han hM
  have hvan : ∀ i < J, ∀ μ : LayerFastIndex S, chargeRetained S K μ →
      multiTaylorCoefficient (fun E => iteratedDeriv i (fun h => g (E, h)) 0 /
        (i.factorial : ℂ)) μ = 0 := by
    intro i hi μ hμ
    rw [multiTaylorCoefficient_slice (by positivity) hr han i μ]
    have hGg : AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S + 1) =>
        g ((fun i => Z (Fin.castAdd 1 i)), Z (Fin.last _))) (Metric.ball 0 (min (4 * B.amplitude) r)) := by
      intro Z hZ
      have hZ' := mem_ball_zero_iff.mp hZ
      have hmem : ((fun i => Z (Fin.castAdd 1 i)), Z (Fin.last _)) ∈
          Metric.ball (0 : ComplexSpace (layerFastDimension S)) (4 * B.amplitude) ×ˢ
            Metric.ball (0 : ℂ) r :=
        ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt (norm_fastPart_le Z)
            (lt_of_lt_of_le hZ' (min_le_left _ _))),
          mem_ball_zero_iff.mpr (lt_of_le_of_lt (norm_le_pi_norm Z _)
            (lt_of_lt_of_le hZ' (min_le_right _ _)))⟩
      exact (han _ hmem).comp_of_eq ((analyticAt_fastPart Z).prod (analyticAt_coord Z _)) rfl
    have hfeq : (fun Z : ComplexSpace (layerFastDimension S + 1) =>
        g ((fun i => Z (Fin.castAdd 1 i)), Z (Fin.last _))) = truncatedResidualZ N K J x := by
      funext Z; simp only [hgdef]
    rw [hfeq] at hGg ⊢
    have hG : ∃ ρ : ℝ, 0 < ρ ∧ AnalyticOnNhd ℂ (truncatedResidualZ N K J x) (Metric.ball 0 ρ) :=
      ⟨min (4 * B.amplitude) r, lt_min (by positivity) hr, hGg⟩
    exact layerTruncatedResidual_coefficient_eq_zero N K J hx hG hμ hi
  -- the trajectory point
  have hX : ‖Complex.exp (-D)‖ ≤ 1 := by
    rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr (by simp; linarith)
  have hY : ‖Complex.exp (-(q - D))‖ ≤ 1 := by
    rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr (by simp; linarith)
  have hXY : Complex.exp (-D) * Complex.exp (-(q - D)) = Complex.exp (-q) := by
    rw [← Complex.exp_add]; ring_nf
  have hEn : ‖layerFastProfile S q D w‖ < 4 * B.amplitude :=
    lt_of_lt_of_le (layerFastProfile_norm_lt S hD0 hD1 hw.1 hw.2.1) (by linarith)
  have hEball : layerFastProfile S q D w ∈
      Metric.ball (0 : ComplexSpace (layerFastDimension S)) (4 * B.amplitude) :=
    mem_ball_zero_iff.mpr hEn
  have hslice : ∀ i < J, ‖iteratedDeriv i (fun h => g (layerFastProfile S q D w, h)) 0 /
      (i.factorial : ℂ)‖ ≤ M / r ^ i * ‖Complex.exp (-q)‖ ^ (K + 1) := by
    intro i hi
    have h := charge_vanishing_bound S K hA (hsa i) (fun E hE => hsb i E hE) (hvan i hi)
      hw.1 hw.2.1 hX hY
    rw [hXY, ← layerFastProfile_eq_scaled S q D w] at h
    exact h
  -- the inverse clock lies in the half dummy disk
  have hh : ‖q⁻¹‖ ≤ r / 2 := by
    rw [hrdef, show 2 * δ / ((J : ℝ) + 1) / 2 = δ / ((J : ℝ) + 1) by ring,
      le_div_iff₀ (by positivity)]
    exact hJ
  have hrem := hsr J _ hEball q⁻¹ hh
  have hhr : ‖q⁻¹‖ / r ≤ 1 / 2 := by
    rw [div_le_iff₀ hr]; linarith
  have hhr0 : 0 ≤ ‖q⁻¹‖ / r := by positivity
  set M' : ℝ := max M 0 with hM'def
  have hMM' : M ≤ M' := le_max_left _ _
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hP0 : 0 ≤ ‖Complex.exp (-q)‖ ^ (K + 1) := by positivity
  have hsum : ‖∑ i ∈ Finset.range J, iteratedDeriv i (fun h => g (layerFastProfile S q D w, h)) 0 /
      (i.factorial : ℂ) * q⁻¹ ^ i‖ ≤ 2 * M' * ‖Complex.exp (-q)‖ ^ (K + 1) := by
    refine le_trans (norm_sum_le _ _) ?_
    have hterm : ∀ i ∈ Finset.range J,
        ‖iteratedDeriv i (fun h => g (layerFastProfile S q D w, h)) 0 / (i.factorial : ℂ) *
          q⁻¹ ^ i‖ ≤ M' * ‖Complex.exp (-q)‖ ^ (K + 1) * (1 / 2 : ℝ) ^ i := by
      intro i hi
      rw [norm_mul, norm_pow]
      have h1 := hslice i (Finset.mem_range.mp hi)
      have h2 : M / r ^ i * ‖Complex.exp (-q)‖ ^ (K + 1) * ‖q⁻¹‖ ^ i =
          M * ‖Complex.exp (-q)‖ ^ (K + 1) * (‖q⁻¹‖ / r) ^ i := by
        have key : ∀ a b c d : ℝ, a / d ^ i * b * c ^ i = a * b * (c / d) ^ i := by
          intro a b c d; rw [div_pow]; ring
        exact key _ _ _ _
      have h3 : (‖q⁻¹‖ / r) ^ i ≤ (1 / 2 : ℝ) ^ i := pow_le_pow_left₀ hhr0 hhr i
      calc _ ≤ M / r ^ i * ‖Complex.exp (-q)‖ ^ (K + 1) * ‖q⁻¹‖ ^ i :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = M * ‖Complex.exp (-q)‖ ^ (K + 1) * (‖q⁻¹‖ / r) ^ i := h2
        _ ≤ M' * ‖Complex.exp (-q)‖ ^ (K + 1) * (‖q⁻¹‖ / r) ^ i := by gcongr
        _ ≤ M' * ‖Complex.exp (-q)‖ ^ (K + 1) * (1 / 2 : ℝ) ^ i := by gcongr
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.mul_sum]
    have hgeom : ∑ i ∈ Finset.range J, (1 / 2 : ℝ) ^ i ≤ 2 := sum_geometric_two_le J
    calc _ ≤ M' * ‖Complex.exp (-q)‖ ^ (K + 1) * 2 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * M' * ‖Complex.exp (-q)‖ ^ (K + 1) := by ring
  have hrem' : 2 * M * (‖q⁻¹‖ / r) ^ J ≤ 2 * M' * (1 / 2 : ℝ) ^ J := by
    have := pow_le_pow_left₀ hhr0 hhr J
    have h0 : 0 ≤ (‖q⁻¹‖ / r) ^ J := by positivity
    nlinarith
  have htotal : ‖g (layerFastProfile S q D w, q⁻¹)‖ ≤
      2 * M' * ‖Complex.exp (-q)‖ ^ (K + 1) + 2 * M' * (1 / 2 : ℝ) ^ J := by
    calc _ ≤ 2 * M * (‖q⁻¹‖ / r) ^ J + ‖∑ i ∈ Finset.range J,
          iteratedDeriv i (fun h => g (layerFastProfile S q D w, h)) 0 / (i.factorial : ℂ) *
            q⁻¹ ^ i‖ := by
          have := norm_sub_norm_le (g (layerFastProfile S q D w, q⁻¹))
            (∑ i ∈ Finset.range J, iteratedDeriv i (fun h => g (layerFastProfile S q D w, h)) 0 /
              (i.factorial : ℂ) * q⁻¹ ^ i)
          linarith
      _ ≤ _ := by linarith
  have hhalf : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
  calc ‖layerTruncatedResidual N K J x (layerFastProfile S q D w) q⁻¹‖ =
      ‖g (layerFastProfile S q D w, q⁻¹)‖ := rfl
    _ ≤ 2 * M' * ‖Complex.exp (-q)‖ ^ (K + 1) + 2 * M' * (1 / 2 : ℝ) ^ J := htotal
    _ ≤ 4 * M' * (‖Complex.exp (-q)‖ ^ (K + 1) + (1 / 2 : ℝ) ^ J) := by nlinarith

end Hilbert16.OneRateLayers
