import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.MixedTransformProfile
import Hilbert16.OneRateLayers.Pending.ProfileStripBound
import Hilbert16.OneRateLayers.Pending.PureTransformSmall
import Hilbert16.OneRateLayers.Pending.TaylorTruncation
import Hilbert16.OneRateLayers.TruncatedResidual
/-!
# The normalization residual on the layer trajectory

Modulo the charge ideal the normalization consists of finitely many fixed-side
tails, so its truncation at a slow order proportional to the clock modulus is
holomorphic on a dummy inverse-clock disk. All its retained formal coefficients
cancel in the conjugacy equation; the remaining Taylor coefficients either have
inverse-clock degree at least the truncation order, which makes them
exponentially small, or lie in the charge ideal, where the actual layer
trajectory makes them of the next charge. The mixed retained monomials need not
be small on the fast disk; the field is expanded in them through the charge
budget, and the Taylor remainder is of the next charge on the trajectory.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The normalization residual on the layer trajectory is of the next charge
plus a geometrically small term in the truncation order, uniformly in the slow
point, for inverse clocks of size proportional to the inverse order.
Source: `07-regular.tex:305–321,334–361`. -/
theorem layerNormalResidual_bound {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (hB : B.amplitude ≤ layerChargeAmplitude N) (K : ℕ) :
    ∃ δ T₀ C : ℝ, 0 < δ ∧ ∀ (q D : ℂ), T₀ < q.re → 0 ≤ D.re → D.re ≤ q.re →
      ∀ w ∈ layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius,
      ∀ x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter (2 * N.timeRadius)
        (2 * N.stateRadius) (2 * N.parameterRadius),
      ∀ J : ℕ, ‖q⁻¹‖ * (J + 1) ≤ δ →
        ‖layerNormalResidual N K J x (layerFastProfile S q D w) q⁻¹‖ ≤
          C * (‖Complex.exp (-q)‖ ^ (K + 1) + (1 / 2 : ℝ) ^ J) := by
  obtain ⟨C2, hC2⟩ := layerNormalResidual_sub_truncated N K
  obtain ⟨δ3, C3, hδ3, h3⟩ := chargeMixedTransform_profile_le B K
  obtain ⟨δ4, hδ4, h4⟩ := chargePureTransform_le B hB
  obtain ⟨δ5, C5, hδ5, h5⟩ := layerTruncatedResidual_bound B hB K
  have hNs := N.state_positive
  set C3' : ℝ := max C3 0 with hC3'def
  have hC3' : 0 ≤ C3' := le_max_right _ _
  refine ⟨min (min δ3 δ4) δ5, max 0 (Real.log ((C3' + 1) / N.stateRadius)),
    max C2 0 * C3' ^ (K + 1) + max C5 0, lt_min (lt_min hδ3 hδ4) hδ5, ?_⟩
  intro q D hT hD0 hD1 w hw x hx J hJ
  have hx4 : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
      (4 * N.stateRadius) (4 * N.parameterRadius) := by
    obtain ⟨⟨t, ht, h1⟩, h2, h3⟩ := hx
    have := N.time_positive; have := N.parameter_positive
    exact ⟨⟨t, ht, by linarith⟩, by linarith, by linarith⟩
  have hJ3 : ‖q⁻¹‖ * ((J : ℝ) + 1) ≤ δ3 :=
    le_trans hJ (le_trans (min_le_left _ _) (min_le_left _ _))
  have hJ4 : ‖q⁻¹‖ * ((J : ℝ) + 1) ≤ 2 * δ4 :=
    le_trans hJ (le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith))
  have hJ5 : ‖q⁻¹‖ * ((J : ℝ) + 1) ≤ δ5 := le_trans hJ (min_le_right _ _)
  have hamp := B.amplitude_room
  have hampR : 16 * B.amplitude < R.fastRadius :=
    lt_of_lt_of_le hamp (le_trans (min_le_right _ _) (min_le_left _ _))
  have hampN : 16 * B.amplitude < N.fastRadius :=
    lt_of_lt_of_le hamp (le_trans (min_le_right _ _) (min_le_right _ _))
  have hA := B.amplitude_positive
  have hE := layerFastProfile_norm_lt S hD0 hD1 hw.1 hw.2.1
  -- the layer exponential is small
  have hP : C3' * ‖Complex.exp (-q)‖ ≤ N.stateRadius := by
    have hlt : ‖Complex.exp (-q)‖ < N.stateRadius / (C3' + 1) := by
      rw [Complex.norm_exp, Complex.neg_re]
      have h1 : Real.log ((C3' + 1) / N.stateRadius) < q.re := lt_of_le_of_lt (le_max_right _ _) hT
      have h2 : Real.exp (-q.re) < Real.exp (-Real.log ((C3' + 1) / N.stateRadius)) :=
        Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_neg (Real.log _), Real.exp_log (div_pos (by linarith) hNs), inv_div] at h2
      exact h2
    have hpos : 0 ≤ ‖Complex.exp (-q)‖ := norm_nonneg _
    rw [lt_div_iff₀ (by linarith)] at hlt
    nlinarith
  have hTm : ‖chargeMixedTransform N K J x (layerFastProfile S q D w) q⁻¹‖ ≤
      C3' * ‖Complex.exp (-q)‖ :=
    le_trans (h3 q D hD0 hD1 w hw x hx4 J hJ3)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hTp := h4 J x (layerFastProfile S q D w) q⁻¹ hx4 (by linarith) hJ4
  have hdiff := hC2 J x (layerFastProfile S q D w) q⁻¹ hx (by linarith) (by linarith)
    (by linarith) (le_trans hTm hP)
  have hG := h5 q D hD0 hD1 w hw x hx J hJ5
  have hP0 : 0 ≤ ‖Complex.exp (-q)‖ ^ (K + 1) := by positivity
  have hhalf : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
  have hX : 0 ≤ ‖Complex.exp (-q)‖ ^ (K + 1) + (1 / 2 : ℝ) ^ J := by positivity
  have hTmK : ‖chargeMixedTransform N K J x (layerFastProfile S q D w) q⁻¹‖ ^ (K + 1) ≤
      C3' ^ (K + 1) * ‖Complex.exp (-q)‖ ^ (K + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hTm _
  have hC2' : C2 * ‖chargeMixedTransform N K J x (layerFastProfile S q D w) q⁻¹‖ ^ (K + 1) ≤
      max C2 0 * C3' ^ (K + 1) * (‖Complex.exp (-q)‖ ^ (K + 1) + (1 / 2 : ℝ) ^ J) := by
    calc _ ≤ max C2 0 * ‖chargeMixedTransform N K J x (layerFastProfile S q D w) q⁻¹‖ ^ (K + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C2 0 * (C3' ^ (K + 1) * ‖Complex.exp (-q)‖ ^ (K + 1)) :=
          mul_le_mul_of_nonneg_left hTmK (le_max_right _ _)
      _ ≤ max C2 0 * C3' ^ (K + 1) * (‖Complex.exp (-q)‖ ^ (K + 1) + (1 / 2 : ℝ) ^ J) := by
          have : 0 ≤ max C2 0 * C3' ^ (K + 1) := mul_nonneg (le_max_right _ _) (by positivity)
          nlinarith
  have hC5' : C5 * (‖Complex.exp (-q)‖ ^ (K + 1) + (1 / 2 : ℝ) ^ J) ≤
      max C5 0 * (‖Complex.exp (-q)‖ ^ (K + 1) + (1 / 2 : ℝ) ^ J) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hX
  calc ‖layerNormalResidual N K J x (layerFastProfile S q D w) q⁻¹‖ ≤
      ‖layerNormalResidual N K J x (layerFastProfile S q D w) q⁻¹ -
        layerTruncatedResidual N K J x (layerFastProfile S q D w) q⁻¹‖ +
      ‖layerTruncatedResidual N K J x (layerFastProfile S q D w) q⁻¹‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by nlinarith

end Hilbert16.OneRateLayers
