import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerTailRequest
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.TransformOrderBound
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Smallness of the reduced transform on the layer trajectory
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma sum_half_pows_le (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
  have hformula :
      ((1 / 2 : ℝ) ^ J - 1) / ((1 / 2 : ℝ) - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J := by ring
  rw [hformula]
  linarith

private lemma gevrey_slow_sum_le {J : ℕ} {h C δ : ℝ}
    (hC : 0 ≤ C) (hh : ‖h‖ * (J + 1) ≤ δ) (hδ : δ * C ≤ 1 / 2) :
    ∑ j ∈ Finset.range J, ‖h‖ ^ j * C ^ (j + 1) * (j.factorial : ℝ) ≤ 2 * C := by
  have hterm : ∀ j ∈ Finset.range J,
      ‖h‖ ^ j * C ^ (j + 1) * (j.factorial : ℝ) ≤ C * (1 / 2 : ℝ) ^ j := by
    intro j hj
    have hjlt : j < J := Finset.mem_range.mp hj
    have hfact : (j.factorial : ℝ) ≤ ((J + 1 : ℕ) : ℝ) ^ j := by
      have h₁ : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by
        exact_mod_cast Nat.factorial_le_pow j
      have hbase : (j : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show j ≤ J + 1 by omega)
      have h₂ : (j : ℝ) ^ j ≤ ((J + 1 : ℕ) : ℝ) ^ j := by
        gcongr
      exact h₁.trans h₂
    have hr : ‖h‖ * (J + 1) * C ≤ 1 / 2 := by
      calc
        ‖h‖ * (J + 1) * C ≤ δ * C := mul_le_mul_of_nonneg_right hh hC
        _ ≤ 1 / 2 := hδ
    calc
      ‖h‖ ^ j * C ^ (j + 1) * (j.factorial : ℝ) ≤
          ‖h‖ ^ j * C ^ (j + 1) * ((J + 1 : ℕ) : ℝ) ^ j := by
            gcongr
      _ = C * (‖h‖ * (J + 1) * C) ^ j := by
            rw [pow_succ]
            have hpow : (‖h‖ * (J + 1) * C) ^ j =
                ‖h‖ ^ j * ((J + 1 : ℕ) : ℝ) ^ j * C ^ j := by
              rw [mul_pow, mul_pow]
              simp only [Nat.cast_add, Nat.cast_one]
            calc
              ‖h‖ ^ j * (C ^ j * C) * ((J + 1 : ℕ) : ℝ) ^ j =
                  C * (‖h‖ ^ j * ((J + 1 : ℕ) : ℝ) ^ j * C ^ j) := by ring
              _ = C * (‖h‖ * (J + 1) * C) ^ j := by rw [← hpow]
      _ ≤ C * (1 / 2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) hC
  calc
    ∑ j ∈ Finset.range J, ‖h‖ ^ j * C ^ (j + 1) * (j.factorial : ℝ) ≤
        ∑ j ∈ Finset.range J, C * (1 / 2 : ℝ) ^ j :=
      Finset.sum_le_sum fun j hj => hterm j hj
    _ = C * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by
      rw [← Finset.mul_sum]
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left (sum_half_pows_le J) hC
    _ = 2 * C := by ring

private lemma gevrey_slow_sum_le_add {J : ℕ} {h C₁ C₂ δ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hh : ‖h‖ * (J + 1) ≤ δ) (hδ₁ : δ * C₁ ≤ 1 / 2)
    (hδ₂ : δ * C₂ ≤ 1 / 2) :
    ∑ j ∈ Finset.range J,
      ‖h‖ ^ j * (C₁ ^ (j + 1) + C₂ ^ (j + 1)) * (j.factorial : ℝ) ≤
        2 * (C₁ + C₂) := by
  have h₁ := gevrey_slow_sum_le hC₁ hh hδ₁
  have h₂ := gevrey_slow_sum_le hC₂ hh hδ₂
  calc
    Finset.sum (Finset.range J) (fun j : ℕ =>
        ‖h‖ ^ j * (C₁ ^ (j + 1) + C₂ ^ (j + 1)) * (j.factorial : ℝ)) =
      Finset.sum (Finset.range J) (fun j : ℕ =>
        (‖h‖ ^ j * C₁ ^ (j + 1) * (j.factorial : ℝ)) +
          (‖h‖ ^ j * C₂ ^ (j + 1) * (j.factorial : ℝ)) ) :=
      Finset.sum_congr rfl (by
        intro j hj
        ring)
    _ = Finset.sum (Finset.range J)
          (fun j : ℕ => ‖h‖ ^ j * C₁ ^ (j + 1) * (j.factorial : ℝ)) +
        Finset.sum (Finset.range J)
          (fun j : ℕ => ‖h‖ ^ j * C₂ ^ (j + 1) * (j.factorial : ℝ)) := by
            rw [Finset.sum_add_distrib]
    _ ≤ 2 * C₁ + 2 * C₂ := add_le_add h₁ h₂
    _ = 2 * (C₁ + C₂) := by ring

/-- On the layer trajectory the reduced transform is small: its pure one-side tails are small by the amplitude room, and its mixed retained monomials carry the layer exponential. -/
theorem chargeTransform_profile_small {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (hB : B.amplitude ≤ layerChargeAmplitude N) (K : ℕ) :
    ∃ δ T₀ : ℝ, 0 < δ ∧ ∀ (q D : ℂ), T₀ < q.re → 0 ≤ D.re → D.re ≤ q.re →
      ∀ w ∈ layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius,
      ∀ x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
        (4 * N.stateRadius) (4 * N.parameterRadius),
      ∀ J : ℕ, ‖q⁻¹‖ * (J + 1) ≤ δ →
        ‖chargeTransform N K J x (layerFastProfile S q D w) q⁻¹‖ ≤ N.stateRadius / 4 := by
  classical
  obtain ⟨C, M, hCnonneg, hMnonneg, hOrderBound⟩ := chargeTransform_order_bound B hB K
  let CL := N.constant true (.left 0)
  let CR := N.constant true (.right 0)
  let C' : ℝ := 1 + C + CL + CR
  have hCL : 0 < CL := N.constant_positive true (.left 0)
  have hCR : 0 < CR := N.constant_positive true (.right 0)
  have hC'pos : 0 < C' := by
    dsimp [C', CL, CR]
    positivity
  have hCLC' : CL ≤ C' := by
    dsimp [C']
    linarith [hCR, hCnonneg]
  have hCRC' : CR ≤ C' := by
    dsimp [C']
    linarith [hCL, hCnonneg]
  have hCC' : C ≤ C' := by
    dsimp [C']
    linarith [hCL, hCR]
  let δ : ℝ := 1 / (2 * C')
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδC' : δ * C' ≤ 1 / 2 := by
    dsimp [δ]
    have hC'ne : C' ≠ 0 := ne_of_gt hC'pos
    field_simp [hC'ne]
    norm_num
  have hδCL : δ * CL ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hCLC' hδpos.le).trans hδC'
  have hδCR : δ * CR ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hCRC' hδpos.le).trans hδC'
  have hδC : δ * C ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hCC' hδpos.le).trans hδC'
  let ε : ℝ := N.stateRadius / (16 * C' * (M + 1))
  have hεpos : 0 < ε := by
    dsimp [ε]
    have hdenom : 0 < 16 * C' * (M + 1) := by
      refine mul_pos (mul_pos (by norm_num) hC'pos) (by linarith)
    exact div_pos N.state_positive hdenom
  have hTevent : ∀ᶠ t : ℝ in Filter.atTop, Real.exp (-t) < ε :=
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (Iio_mem_nhds hεpos)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hTevent
  refine ⟨δ, T₀, hδpos, ?_⟩
  intro q D hT hD hDq w hw x hx J hqJ
  let ρ : ℝ := B.amplitude / N.fastRadius
  let e : ℝ := Real.exp (-q.re)
  have hρ : 0 ≤ ρ := div_nonneg B.amplitude_positive.le N.fast_positive.le
  have hsmallExp : e ≤ ε := (hT₀ q.re hT.le).le
  have hqJnorm : ‖(‖q⁻¹‖ : ℝ)‖ * (J + 1) ≤ δ := by
    rw [Real.norm_of_nonneg (norm_nonneg (q⁻¹))]
    exact hqJ
  have hPureBoundAmp : B.amplitude ≤
      N.stateRadius * N.fastRadius / (256 * (1 + CL + CR)) := by
    have hroom := hB
    unfold layerChargeAmplitude at hroom
    have h' := hroom.trans (min_le_right
      (N.stateRadius * R.fastRadius / (256 * R.bound))
      (N.stateRadius * N.fastRadius / (256 * (1 + CL + CR))))
    simpa [CL, CR] using h'
  have hρbound : ρ ≤ N.stateRadius / (256 * (1 + CL + CR)) := by
    apply (div_le_iff₀ N.fast_positive).2
    calc
      B.amplitude ≤ N.stateRadius * N.fastRadius / (256 * (1 + CL + CR)) := hPureBoundAmp
      _ = (N.stateRadius / (256 * (1 + CL + CR))) * N.fastRadius := by ring
  have hPureSmall : 2 * ρ * (CL + CR) ≤ N.stateRadius / 128 := by
    have hsum : 0 ≤ CL + CR := add_nonneg hCL.le hCR.le
    calc
      2 * ρ * (CL + CR) ≤
          2 * (N.stateRadius / (256 * (1 + CL + CR))) * (CL + CR) := by
            gcongr
      _ = (N.stateRadius / 128) * ((CL + CR) / (1 + CL + CR)) := by
            field_simp
            ring
      _ ≤ N.stateRadius / 128 := by
            have hfrac : (CL + CR) / (1 + CL + CR) ≤ 1 :=
              div_le_one_of_le₀ (by linarith) (by positivity)
            have hradius : 0 ≤ N.stateRadius / 128 :=
              div_nonneg N.state_positive.le (by norm_num)
            simpa only [mul_one] using (mul_le_mul_of_nonneg_left hfrac hradius)
  have hsmallMixed : e * (M * (2 * C)) ≤ N.stateRadius / 8 := by
    have hMC : M * (2 * C) ≤ (M + 1) * (2 * C') := by
      have h1 : 0 ≤ 2 * C := by linarith
      have h2 : 2 * C ≤ 2 * C' := by linarith [hCC']
      have h3 : M ≤ M + 1 := by linarith
      nlinarith
    have hepos : 0 ≤ e := (Real.exp_pos _).le
    calc
      e * (M * (2 * C)) ≤ e * ((M + 1) * (2 * C')) :=
        mul_le_mul_of_nonneg_left hMC hepos
      _ ≤ ε * ((M + 1) * (2 * C')) :=
        mul_le_mul_of_nonneg_right hsmallExp (by positivity)
      _ = N.stateRadius / 8 := by
        dsimp [ε]
        have h1 : C' ≠ 0 := ne_of_gt hC'pos
        have h2 : M + 1 ≠ 0 := by linarith
        field_simp
        ring
  have hPureSlow :
      (∑ j ∈ Finset.range J, ‖q⁻¹‖ ^ j *
        (ρ * (CL ^ (j + 1) + CR ^ (j + 1)) * (j.factorial : ℝ))) ≤
        2 * ρ * (CL + CR) := by
    have hBaseRaw := gevrey_slow_sum_le_add (h := ‖q⁻¹‖) hCL.le hCR.le hqJnorm hδCL hδCR
    have hBase :
        ∑ j ∈ Finset.range J,
          ‖q⁻¹‖ ^ j * (CL ^ (j + 1) + CR ^ (j + 1)) * (j.factorial : ℝ) ≤
          2 * (CL + CR) := by
      simpa only [Real.norm_of_nonneg (norm_nonneg (q⁻¹))] using hBaseRaw
    have hEq :
        (∑ j ∈ Finset.range J, ‖q⁻¹‖ ^ j *
          (ρ * (CL ^ (j + 1) + CR ^ (j + 1)) * (j.factorial : ℝ))) =
          ρ * (∑ j ∈ Finset.range J,
            ‖q⁻¹‖ ^ j * (CL ^ (j + 1) + CR ^ (j + 1)) * (j.factorial : ℝ)) := by
      calc
        (∑ j ∈ Finset.range J, ‖q⁻¹‖ ^ j *
            (ρ * (CL ^ (j + 1) + CR ^ (j + 1)) * (j.factorial : ℝ))) =
            ∑ j ∈ Finset.range J, ρ *
              (‖q⁻¹‖ ^ j * (CL ^ (j + 1) + CR ^ (j + 1)) * (j.factorial : ℝ)) := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                ring
        _ = ρ * (∑ j ∈ Finset.range J,
              ‖q⁻¹‖ ^ j * (CL ^ (j + 1) + CR ^ (j + 1)) * (j.factorial : ℝ)) := by
                rw [Finset.mul_sum]
    rw [hEq]
    calc
      ρ * (∑ j ∈ Finset.range J,
          ‖q⁻¹‖ ^ j * (CL ^ (j + 1) + CR ^ (j + 1)) * (j.factorial : ℝ)) ≤
          ρ * (2 * (CL + CR)) := mul_le_mul_of_nonneg_left hBase hρ
      _ = 2 * ρ * (CL + CR) := by ring
  have hMixedSlow :
      (∑ j ∈ Finset.range J, ‖q⁻¹‖ ^ j * (e * (M * C ^ (j + 1) * (j.factorial : ℝ)))) ≤
        e * M * (2 * C) := by
    have hSlowRaw := gevrey_slow_sum_le (h := ‖q⁻¹‖) hCnonneg hqJnorm hδC
    have hSlow :
        ∑ j ∈ Finset.range J, ‖q⁻¹‖ ^ j * C ^ (j + 1) * (j.factorial : ℝ) ≤ 2 * C := by
      simpa only [Real.norm_of_nonneg (norm_nonneg (q⁻¹))] using hSlowRaw
    have hterm : ∀ j ∈ Finset.range J,
        ‖q⁻¹‖ ^ j * (e * (M * C ^ (j + 1) * (j.factorial : ℝ))) ≤
          e * M * (‖q⁻¹‖ ^ j * C ^ (j + 1) * (j.factorial : ℝ)) := by
      intro j hj
      calc
        ‖q⁻¹‖ ^ j * (e * (M * C ^ (j + 1) * (j.factorial : ℝ))) =
            e * M * (‖q⁻¹‖ ^ j * C ^ (j + 1) * (j.factorial : ℝ)) := by ring
        _ ≤ e * M * (‖q⁻¹‖ ^ j * C ^ (j + 1) * (j.factorial : ℝ)) := le_rfl
    calc
      ∑ j ∈ Finset.range J, ‖q⁻¹‖ ^ j * (e * (M * C ^ (j + 1) * (j.factorial : ℝ))) ≤
          ∑ j ∈ Finset.range J,
            e * M * (‖q⁻¹‖ ^ j * C ^ (j + 1) * (j.factorial : ℝ)) :=
              Finset.sum_le_sum hterm
      _ = e * M * (∑ j ∈ Finset.range J,
            ‖q⁻¹‖ ^ j * C ^ (j + 1) * (j.factorial : ℝ)) := by
              rw [Finset.mul_sum]
      _ ≤ e * M * (2 * C) :=
            mul_le_mul_of_nonneg_left hSlow (mul_nonneg (Real.exp_pos _).le hMnonneg)
  have hTotal : 2 * ρ * (CL + CR) + e * M * (2 * C) ≤ N.stateRadius / 4 := by
    calc
      2 * ρ * (CL + CR) + e * M * (2 * C) ≤
          N.stateRadius / 128 + N.stateRadius / 8 := by
            apply add_le_add hPureSmall
            calc
              e * M * (2 * C) = e * (M * (2 * C)) := by ring
              _ ≤ N.stateRadius / 8 := hsmallMixed
      _ ≤ N.stateRadius / 4 := by nlinarith [N.state_positive]
  have hExpand :
      chargeTransform N K J x (layerFastProfile S q D w) q⁻¹ =
        ∑ j ∈ Finset.range J, q⁻¹ ^ j *
          ∑' μ, if chargeRetained S K μ then
            N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ else 0 := by
    rfl
  calc
    ‖chargeTransform N K J x (layerFastProfile S q D w) q⁻¹‖ ≤
        ∑ j ∈ Finset.range J,
          ‖q⁻¹‖ ^ j *
            (ρ * (CL ^ (j + 1) + CR ^ (j + 1)) * (j.factorial : ℝ) +
              e * (M * C ^ (j + 1) * (j.factorial : ℝ))) := by
      rw [hExpand]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      obtain ⟨hs, hb⟩ := hOrderBound j q D hD hDq w hw x hx
      have htnorm := norm_tsum_le_tsum_norm hs
      calc
        ‖q⁻¹ ^ j * ∑' μ, if chargeRetained S K μ then
            N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ else 0‖ =
            ‖q⁻¹‖ ^ j * ‖∑' μ, if chargeRetained S K μ then
              N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ else 0‖ := by
              rw [norm_mul, norm_pow]
        _ ≤ ‖q⁻¹‖ ^ j * ∑' μ,
              ‖if chargeRetained S K μ then
                N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ else 0‖ :=
            mul_le_mul_of_nonneg_left htnorm (pow_nonneg (norm_nonneg _) _)
        _ ≤ ‖q⁻¹‖ ^ j *
              (ρ * (CL ^ (j + 1) + CR ^ (j + 1)) * (j.factorial : ℝ) +
                e * (M * C ^ (j + 1) * (j.factorial : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
            have heq : Real.exp (-q.re) * M * C ^ (j + 1) * (j.factorial : ℝ) =
                e * (M * C ^ (j + 1) * (j.factorial : ℝ)) := by ring
            rw [heq] at hb
            exact hb
    _ = (∑ j ∈ Finset.range J, ‖q⁻¹‖ ^ j *
          (ρ * (CL ^ (j + 1) + CR ^ (j + 1)) * (j.factorial : ℝ))) +
        (∑ j ∈ Finset.range J, ‖q⁻¹‖ ^ j *
          (e * (M * C ^ (j + 1) * (j.factorial : ℝ)))) := by
      calc
        _ = Finset.sum (Finset.range J) (fun j : ℕ =>
              (‖q⁻¹‖ ^ j * (ρ * (CL ^ (j + 1) + CR ^ (j + 1)) * (j.factorial : ℝ))) +
              (‖q⁻¹‖ ^ j * (e * (M * C ^ (j + 1) * (j.factorial : ℝ))))) := by
                apply Finset.sum_congr rfl
                intro j hj
                ring
        _ = _ := by rw [Finset.sum_add_distrib]
    _ ≤ 2 * ρ * (CL + CR) + e * M * (2 * C) := add_le_add hPureSlow hMixedSlow
    _ ≤ N.stateRadius / 4 := hTotal

end Hilbert16.OneRateLayers
