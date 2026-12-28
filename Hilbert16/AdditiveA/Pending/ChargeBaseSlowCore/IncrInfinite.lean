import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrAnalytic
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrEstimates
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrJetAnalytic
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrJetConv
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrJetDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrWeightedTaylor
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The infinite-anchor profile jets of the slow increment -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- A real power of `1 + R` against an exponential decay `e^{-c R}` is, for `R ≥ 1`, bounded by a constant times a
negative power of `R`. -/
private theorem incrInfinite_poly_exp_bound (A c P : ℝ) (N : ℕ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → A * (1 + R) ^ P * Real.exp (-c * R) ≤ K * (R⁻¹) ^ N := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P ≤ (n : ℝ) := ⟨⌈P⌉₊, Nat.le_ceil P⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 ^ n * ((N + n).factorial : ℝ) / c ^ (N + n) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact div_nonneg (by positivity) (pow_nonneg hc.le _)
  refine ⟨|A| * M + 1, add_pos_of_nonneg_of_pos (mul_nonneg (abs_nonneg A) hM0) one_pos, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hRnn : 0 ≤ R := hR0.le
  have hexp : 0 < Real.exp (-c * R) := Real.exp_pos _
  have hpow : R ^ (N + n) * Real.exp (-c * R) ≤ ((N + n).factorial : ℝ) / c ^ (N + n) := by
    have hx : (0 : ℝ) ≤ c * R := mul_nonneg hc.le hRnn
    have h1 := Real.pow_div_factorial_le_exp (c * R) hx (N + n)
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : (c * R) ^ (N + n) * Real.exp (-c * R) ≤ ((N + n).factorial : ℝ) := by
      have h3 := mul_le_mul_of_nonneg_right h1 hexp.le
      have h4 : Real.exp (c * R) * Real.exp (-c * R) = 1 := by
        rw [← Real.exp_add]
        simp
      calc (c * R) ^ (N + n) * Real.exp (-c * R)
          ≤ Real.exp (c * R) * ((N + n).factorial : ℝ) * Real.exp (-c * R) := h3
        _ = ((N + n).factorial : ℝ) * (Real.exp (c * R) * Real.exp (-c * R)) := by ring
        _ = ((N + n).factorial : ℝ) := by rw [h4, mul_one]
    rw [le_div_iff₀ (pow_pos hc _)]
    calc R ^ (N + n) * Real.exp (-c * R) * c ^ (N + n)
        = (c * R) ^ (N + n) * Real.exp (-c * R) := by rw [mul_pow]; ring
      _ ≤ ((N + n).factorial : ℝ) := h2
  have hA : (1 + R) ^ P ≤ 2 ^ n * R ^ n := by
    have h1 : (1 + R) ^ P ≤ (1 + R) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hn
    rw [Real.rpow_natCast] at h1
    calc (1 + R) ^ P ≤ (1 + R) ^ n := h1
      _ ≤ (2 * R) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = 2 ^ n * R ^ n := mul_pow 2 R n
  have hX : (1 + R) ^ P * Real.exp (-c * R) * R ^ N ≤ M := by
    have h1 : (1 + R) ^ P * Real.exp (-c * R) * R ^ N ≤ (2 ^ n * R ^ n) * Real.exp (-c * R) * R ^ N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hexp.le) (pow_nonneg hRnn N)
    have h2 : (2 ^ n * R ^ n) * Real.exp (-c * R) * R ^ N = 2 ^ n * (R ^ (N + n) * Real.exp (-c * R)) := by
      rw [pow_add]
      ring
    have h3 : 2 ^ n * (R ^ (N + n) * Real.exp (-c * R)) ≤ 2 ^ n * (((N + n).factorial : ℝ) / c ^ (N + n)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    rw [hM]
    calc (1 + R) ^ P * Real.exp (-c * R) * R ^ N ≤ (2 ^ n * R ^ n) * Real.exp (-c * R) * R ^ N := h1
      _ = 2 ^ n * (R ^ (N + n) * Real.exp (-c * R)) := h2
      _ ≤ 2 ^ n * (((N + n).factorial : ℝ) / c ^ (N + n)) := h3
      _ = 2 ^ n * ((N + n).factorial : ℝ) / c ^ (N + n) := by ring
  have hinv : 0 ≤ (R⁻¹) ^ N := pow_nonneg (inv_nonneg.2 hRnn) N
  have hRN : R ^ N * (R⁻¹) ^ N = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hR0.ne', one_pow]
  have hXnn : 0 ≤ (1 + R) ^ P * Real.exp (-c * R) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) hexp.le
  have hXle : (1 + R) ^ P * Real.exp (-c * R) ≤ M * (R⁻¹) ^ N := by
    have heq : (1 + R) ^ P * Real.exp (-c * R)
        = ((1 + R) ^ P * Real.exp (-c * R) * R ^ N) * (R⁻¹) ^ N := by
      linear_combination (-((1 + R) ^ P * Real.exp (-c * R))) * hRN
    rw [heq]
    exact mul_le_mul_of_nonneg_right hX hinv
  calc A * (1 + R) ^ P * Real.exp (-c * R)
      = A * ((1 + R) ^ P * Real.exp (-c * R)) := by ring
    _ ≤ |A| * ((1 + R) ^ P * Real.exp (-c * R)) := mul_le_mul_of_nonneg_right (le_abs_self A) hXnn
    _ ≤ |A| * (M * (R⁻¹) ^ N) := mul_le_mul_of_nonneg_left hXle (abs_nonneg A)
    _ ≤ (|A| * M + 1) * (R⁻¹) ^ N := by nlinarith [abs_nonneg A, hinv]

/-- The normalized slow increment at the inner point has infinite-anchor profile jets, as the inner entries do.
Proof sketch (as `innerEntry_infinite`): `innerInfinite := incrJet P upper ε`; `incrJet_analytic_bound`,
`incrEntry_weightedTaylor` + `incrTaylor_tendsto` (the anchor hypothesis), Cauchy at `R = ‖q‖` for `infinite_formal`. The bound and anchor hypotheses feed
`incrJet_analytic_bound` and `incrTaylor_tendsto`; `incrEntry_weightedTaylor` needs `0 < ε ≤ 1` (take `ε₀ ≤ 1` in the consumer, or carry
`ε ≤ 1` as below).
Direct argument: exactly as `innerEntry_infinite` and its three inputs (`innerTaylor_tendsto`, `innerJet_analytic_bound`,
`innerEntry_weightedTaylor`) with `incrEntry` in place of `innerEntry`: limits of `z`-Taylor coefficients at the anchors `2^k`
(Cauchy on the capped disc and the anchor bound of the hypotheses), analytic as locally uniform limits; the weighted `τ`-jets of the
increment from those of the slope entry (`A.formal.lateral_bound .slope`, `‖∂_τ^β b(ζ)‖ ≤ K ‖ζ‖^{e·β}`) integrated along the inward path
(`∫ ‖ζ‖^{e·β - 1} … ` against `‖τ^β‖ = ‖χ‖^β ‖z‖^{d e·β} ‖q‖^{-e·β}`: bounded by `(R/‖q‖)^{e·β} ‖z‖^{d e·β}`, and the cap keeps
`‖z‖^d R / ‖q‖ < 128` — so the jets are bounded uniformly), and the normalization's jets (a finite Gevrey sum at `R`, same weights).
Source: `06-additive.tex:783–787,978–1020`. -/
theorem incrEntry_infinite {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) (ε : ℝ)
    (innerFormal : ℕ → ℂ → ComplexSpace a → ℂ) (formalRadius g : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    4 * r < formalRadius → 1 ≤ g →
    (∃ G : ℝ, 1 ≤ G ∧ ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      ‖incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w)‖ ≤ G) →
    (∀ k, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => innerFormal k p.1 p.2)
      (Metric.ball 0 formalRadius ×ˢ room)) →
    (∀ (k : ℕ) (z : ℂ) (w : ComplexSpace a), ‖z‖ < formalRadius → w ∈ room →
      ‖innerFormal k z w‖ ≤ g ^ (k + 1) * (k.factorial : ℝ)) →
    (∃ c A P' : ℝ, 0 < c ∧ 0 < A ∧ 0 < P' ∧
      ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
        ‖z‖ ^ d * R' < 128 * ‖q‖ →
          ‖incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w) - incrEntry P upper ε R' q z (additiveAComplexBoundedCLM C w)‖ ≤ A * (1 + R) ^ P' * Real.exp (-c * R)) →
    (∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w) - ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k‖ ≤
          constant * Real.exp (-(decay * ‖q‖))) →
    ∃ innerInfinite : ℕ → ℂ → ComplexSpace a → ℂ,
      (∀ α, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => innerInfinite α p.1 p.2)
        (additiveInnerRoom θ₀ α₀ upper ×ˢ room)) ∧
      (∀ α, ∃ Cα : ℝ, ∀ (q : ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room → ‖innerInfinite α q w‖ ≤ Cα) ∧
      (∀ N : ℕ, ∃ CN : ℝ, 0 < CN ∧
        ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a),
          q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < r → w ∈ room →
          ‖z‖ ^ d * R < 128 * ‖q‖ →
            ‖incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w) - ∑ α ∈ Finset.range N, innerInfinite α q w * z ^ α‖ ≤
              CN * (‖z‖ ^ N + R⁻¹ ^ N)) ∧
      (∀ α : ℕ, ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
        ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
        ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
        ∀ (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room →
          ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
            ‖innerInfinite α q w - ∑ k ∈ Finset.range J,
                (iteratedDeriv α (fun z => innerFormal k z w) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k‖ ≤
              constant * Real.exp (-(decay * ‖q‖))) := by
  intro d r room h4r hg hG hanal hbound hanch hformal
  obtain ⟨p₀, hp₀, hformal⟩ := hformal
  have hr0 : 0 < r := by
    show 0 < additiveAChargeRadius (additiveASlowDenominator S)
    unfold additiveAChargeRadius
    positivity
  have hθ3 : (3 : ℝ) ≤ θ₀ := by
    have h1 : (1 : ℝ) ≤ max 1 L.geometry.threshold := le_max_left _ _
    linarith
  have hJ := incrJet_analytic_bound P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper ε hanch hG
  have hWT := incrEntry_weightedTaylor P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper ε hanch hG
  have hTT := incrTaylor_tendsto P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper ε hanch
  have hEA := incrEntry_analytic P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper ε
  dsimp only at hEA
  refine ⟨fun α q w => incrJet P upper ε α q (additiveAComplexBoundedCLM C w), fun α => (hJ α).1,
    fun α => (hJ α).2, ?_, ?_⟩
  · -- anchor expansion
    intro N
    obtain ⟨CW, hCW, hWTN⟩ := hWT N
    choose Aa cc Pp hAa hcc0 hPp0 hTTa using hTT
    have hKK : ∀ α : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
        Aa α * (1 + R) ^ Pp α * Real.exp (-cc α * R) ≤ K * (R⁻¹) ^ N :=
      fun α => incrInfinite_poly_exp_bound (Aa α) (cc α) (Pp α) N (hcc0 α)
    choose Kk hKk0 hKk using hKK
    obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = ∑ α ∈ Finset.range N, |Kk α| * r ^ α := ⟨_, rfl⟩
    have hKc0 : 0 ≤ Kc := by
      rw [hKc]
      exact Finset.sum_nonneg fun α _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr0.le α)
    refine ⟨CW + Kc, by linarith, fun R q z w hq hqR hz hw hzR => ?_⟩
    try dsimp only
    have hqre : θ₀ < q.re := by
      unfold additiveInnerRoom at hq
      exact hq.1
    have hR1 : 1 ≤ R := by linarith [Complex.re_le_norm q]
    have hRnn : (0 : ℝ) ≤ R := by linarith
    have hnzN : 0 ≤ ‖z‖ ^ N := pow_nonneg (norm_nonneg z) N
    have hinvN : 0 ≤ (R⁻¹) ^ N := pow_nonneg (inv_nonneg.2 hRnn) N
    have hA1 := hWTN R q z w hq hqR hz hw hzR
    have hdiff : ‖∑ α ∈ Finset.range N, (incrTaylor P upper ε R α q (additiveAComplexBoundedCLM C w) -
        incrJet P upper ε α q (additiveAComplexBoundedCLM C w)) * z ^ α‖ ≤ Kc * (R⁻¹) ^ N := by
      rw [hKc, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
      rw [norm_mul, norm_pow]
      have hz' : ‖z‖ ^ α ≤ r ^ α := pow_le_pow_left₀ (norm_nonneg z) hz.le α
      have hT := hTTa α R q w hq hqR hR1 hw
      have hK := hKk α R hR1
      have hb : 0 ≤ Aa α * (1 + R) ^ Pp α * Real.exp (-cc α * R) :=
        mul_nonneg (mul_nonneg (hAa α).le (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le
      have h2 : 0 ≤ (R⁻¹) ^ N * r ^ α := mul_nonneg hinvN (pow_nonneg hr0.le α)
      have h3 := mul_le_mul_of_nonneg_right (le_abs_self (Kk α)) h2
      calc ‖incrTaylor P upper ε R α q (additiveAComplexBoundedCLM C w) -
            incrJet P upper ε α q (additiveAComplexBoundedCLM C w)‖ * ‖z‖ ^ α
          ≤ (Aa α * (1 + R) ^ Pp α * Real.exp (-cc α * R)) * r ^ α :=
            mul_le_mul hT hz' (pow_nonneg (norm_nonneg z) α) hb
        _ ≤ (Kk α * (R⁻¹) ^ N) * r ^ α := mul_le_mul_of_nonneg_right hK (pow_nonneg hr0.le α)
        _ = Kk α * ((R⁻¹) ^ N * r ^ α) := by ring
        _ ≤ |Kk α| * ((R⁻¹) ^ N * r ^ α) := h3
        _ = |Kk α| * r ^ α * (R⁻¹) ^ N := by ring
    have hsplit : incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w) -
          ∑ α ∈ Finset.range N, incrJet P upper ε α q (additiveAComplexBoundedCLM C w) * z ^ α =
        (incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w) -
            ∑ α ∈ Finset.range N, incrTaylor P upper ε R α q (additiveAComplexBoundedCLM C w) * z ^ α) +
          ∑ α ∈ Finset.range N, (incrTaylor P upper ε R α q (additiveAComplexBoundedCLM C w) -
            incrJet P upper ε α q (additiveAComplexBoundedCLM C w)) * z ^ α := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    calc _ ≤ ‖incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w) -
              ∑ α ∈ Finset.range N, incrTaylor P upper ε R α q (additiveAComplexBoundedCLM C w) * z ^ α‖ +
            ‖∑ α ∈ Finset.range N, (incrTaylor P upper ε R α q (additiveAComplexBoundedCLM C w) -
              incrJet P upper ε α q (additiveAComplexBoundedCLM C w)) * z ^ α‖ := norm_add_le _ _
      _ ≤ CW * ‖z‖ ^ N + Kc * (R⁻¹) ^ N := add_le_add hA1 hdiff
      _ ≤ (CW + Kc) * (‖z‖ ^ N + (R⁻¹) ^ N) := by
        nlinarith [mul_nonneg hCW.le hinvN, mul_nonneg hKc0 hnzN, mul_nonneg hCW.le hnzN,
          mul_nonneg hKc0 hinvN]
  · -- formal approximation through the Cauchy estimate on a fixed circle
    intro α
    obtain ⟨Aa, cc, Pp, hAa, hcc0, hPp0, hTTa⟩ := hTT α
    refine ⟨p₀, hp₀, fun p hp hpp => ?_⟩
    obtain ⟨decay₁, constant₁, hdec₁, hconst₁, hF⟩ := hformal p hp hpp
    obtain ⟨Kq, hKq0, hKq⟩ := incrInfinite_poly_exp_bound 1 (cc / 2) Pp 0 (by linarith)
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min r 1 / 2 := ⟨_, rfl⟩
    have hρpos : 0 < ρ := by
      rw [hρ]
      have := lt_min hr0 one_pos
      linarith
    have hρle : ρ ≤ 1 / 2 := by
      rw [hρ]
      have := min_le_right r 1
      linarith
    have hρr : ρ ≤ r := by
      rw [hρ]
      have := min_le_left r 1
      linarith
    obtain ⟨dd, hdd⟩ : ∃ dd : ℝ, dd = min decay₁ (cc / 2) := ⟨_, rfl⟩
    have hdd0 : 0 < dd := by
      rw [hdd]
      exact lt_min hdec₁ (by linarith)
    have hddle : dd ≤ cc / 2 := by
      rw [hdd]
      exact min_le_right _ _
    have hddle' : dd ≤ decay₁ := by
      rw [hdd]
      exact min_le_left _ _
    refine ⟨dd, Aa * Kq + constant₁ / ρ ^ α, hdd0,
      add_pos (mul_pos hAa hKq0) (div_pos hconst₁ (pow_pos hρpos α)), ?_⟩
    intro q w hq hw J hJ1 hJ2
    try dsimp only
    have hqre : θ₀ < q.re := by
      unfold additiveInnerRoom at hq
      exact hq.1
    have hqx : 3 ≤ ‖q‖ := by linarith [Complex.re_le_norm q]
    have hq0 : 0 < ‖q‖ := by linarith
    have hqR : ‖q‖ < 2 * ‖q‖ := by linarith
    have hx1 : (1 : ℝ) ≤ ‖q‖ := by linarith
    have hFan : ∀ z : ℂ, ‖z‖ ≤ ρ →
        AnalyticAt ℂ (fun z => incrEntry P upper ε ‖q‖ q z (additiveAComplexBoundedCLM C w)) z := by
      intro z hz
      have hz1 : ‖z‖ < 2 * r := by linarith
      have hzd : ‖z‖ ^ d * ‖q‖ < 128 * ‖q‖ := by
        have h1 : ‖z‖ ^ d ≤ 1 := pow_le_one₀ (norm_nonneg z) (by linarith)
        have h2 : ‖z‖ ^ d * ‖q‖ ≤ 1 * ‖q‖ := mul_le_mul_of_nonneg_right h1 hq0.le
        linarith
      have hA := hEA ‖q‖ (q, z, w) ⟨hq, hqR, hz1, hw, hzd⟩
      have hf : AnalyticAt ℂ (fun x : ℂ => ((q, x, w) : ℂ × ℂ × ComplexSpace a)) z :=
        analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
      exact AnalyticAt.comp (f := fun x : ℂ => ((q, x, w) : ℂ × ℂ × ComplexSpace a)) (x := z) hA hf
    have hGan : ∀ (k : ℕ) (z : ℂ), ‖z‖ ≤ ρ → AnalyticAt ℂ (fun z => innerFormal k z w) z := by
      intro k z hz
      have hball : (z, w) ∈ Metric.ball (0 : ℂ) formalRadius ×ˢ room := by
        refine ⟨?_, hw⟩
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      have hf : AnalyticAt ℂ (fun x : ℂ => ((x, w) : ℂ × ComplexSpace a)) z :=
        analyticAt_id.prod analyticAt_const
      exact AnalyticAt.comp (f := fun x : ℂ => ((x, w) : ℂ × ComplexSpace a)) (x := z) (hanal k (z, w) hball) hf
    have hDiff : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ,
        DifferentiableAt ℂ (fun z => incrEntry P upper ε ‖q‖ q z (additiveAComplexBoundedCLM C w) -
          ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k) z := by
      intro z hz
      have hz' : ‖z‖ ≤ ρ := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        exact hz
      refine DifferentiableAt.sub (hFan z hz').differentiableAt ?_
      refine DifferentiableAt.fun_sum fun k _ => ?_
      exact (hGan k z hz').differentiableAt.mul_const _
    have hDOn : DifferentiableOn ℂ (fun z => incrEntry P upper ε ‖q‖ q z (additiveAComplexBoundedCLM C w) -
        ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k) (Metric.closedBall (0 : ℂ) ρ) :=
      fun z hz => (hDiff z hz).differentiableWithinAt
    have hDCC := hDOn.diffContOnCl_ball (subset_refl _)
    have hSph : ∀ z ∈ Metric.sphere (0 : ℂ) ρ,
        ‖incrEntry P upper ε ‖q‖ q z (additiveAComplexBoundedCLM C w) -
          ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k‖ ≤ constant₁ * Real.exp (-(decay₁ * ‖q‖)) := by
      intro z hz
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have hz' : ‖z‖ ≤ ρ := hz.le
      have hz1 : ‖z‖ ≤ 1 := by linarith
      have hzd : ‖z‖ ^ d * ‖q‖ < 128 * ‖q‖ := by
        have h1 : ‖z‖ ^ d ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1
        have h2 : ‖z‖ ^ d * ‖q‖ ≤ 1 * ‖q‖ := mul_le_mul_of_nonneg_right h1 hq0.le
        linarith
      have hvalid : InnerValid θ₀ α₀ upper d r ‖q‖ q z := by
        unfold InnerValid
        exact ⟨hq, hqR, by linarith, hzd⟩
      exact hF ‖q‖ q z w hvalid hw J hJ1 hJ2
    have hLio := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le α hρpos hDCC hSph
    have h0 : ‖(0 : ℂ)‖ ≤ ρ := by
      rw [norm_zero]
      exact hρpos.le
    have hFc : ContDiffAt ℂ α (fun z => incrEntry P upper ε ‖q‖ q z (additiveAComplexBoundedCLM C w)) 0 :=
      (hFan 0 h0).contDiffAt
    have hTerm : ∀ k ∈ Finset.range J,
        ContDiffAt ℂ α (fun z => innerFormal k z w * q⁻¹ ^ k) 0 :=
      fun k _ => (hGan k 0 h0).contDiffAt.mul contDiffAt_const
    have hSc : ContDiffAt ℂ α (fun z => ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k) 0 :=
      ContDiffAt.sum hTerm
    have hlin : iteratedDeriv α (fun z => incrEntry P upper ε ‖q‖ q z (additiveAComplexBoundedCLM C w) -
          ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k) 0 =
        iteratedDeriv α (fun z => incrEntry P upper ε ‖q‖ q z (additiveAComplexBoundedCLM C w)) 0 -
          ∑ k ∈ Finset.range J, iteratedDeriv α (fun z => innerFormal k z w) 0 * q⁻¹ ^ k := by
      rw [iteratedDeriv_fun_sub hFc hSc, iteratedDeriv_fun_sum hTerm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      exact iteratedDeriv_mul_const_field _ _
    have hfac : (0 : ℝ) < (α.factorial : ℝ) := by positivity
    have hfac' : (α.factorial : ℝ) ≠ 0 := hfac.ne'
    have hid : incrTaylor P upper ε ‖q‖ α q (additiveAComplexBoundedCLM C w) -
          ∑ k ∈ Finset.range J, (iteratedDeriv α (fun z => innerFormal k z w) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k =
        iteratedDeriv α (fun z => incrEntry P upper ε ‖q‖ q z (additiveAComplexBoundedCLM C w) -
          ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k) 0 / (α.factorial : ℂ) := by
      rw [hlin, sub_div, Finset.sum_div]
      unfold incrTaylor
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    have hTS : ‖incrTaylor P upper ε ‖q‖ α q (additiveAComplexBoundedCLM C w) -
          ∑ k ∈ Finset.range J, (iteratedDeriv α (fun z => innerFormal k z w) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k‖ ≤
        constant₁ * Real.exp (-(decay₁ * ‖q‖)) / ρ ^ α := by
      rw [hid, norm_div, Complex.norm_natCast]
      calc ‖iteratedDeriv α (fun z => incrEntry P upper ε ‖q‖ q z (additiveAComplexBoundedCLM C w) -
              ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k) 0‖ / (α.factorial : ℝ)
          ≤ ((α.factorial : ℝ) * (constant₁ * Real.exp (-(decay₁ * ‖q‖))) / ρ ^ α) / (α.factorial : ℝ) := by
            gcongr
        _ = constant₁ * Real.exp (-(decay₁ * ‖q‖)) / ρ ^ α := by
            field_simp
    have hJT : ‖incrJet P upper ε α q (additiveAComplexBoundedCLM C w) -
          incrTaylor P upper ε ‖q‖ α q (additiveAComplexBoundedCLM C w)‖ ≤
        Aa * (1 + ‖q‖) ^ Pp * Real.exp (-cc * ‖q‖) := by
      rw [norm_sub_rev]
      exact hTTa ‖q‖ q w hq hqR hx1 hw
    have hKq' := hKq ‖q‖ hx1
    rw [one_mul, pow_zero, mul_one] at hKq'
    have hexpsplit : Real.exp (-cc * ‖q‖) = Real.exp (-(cc / 2) * ‖q‖) * Real.exp (-(cc / 2) * ‖q‖) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hE1 : Real.exp (-(cc / 2) * ‖q‖) ≤ Real.exp (-(dd * ‖q‖)) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_right hddle hq0.le
      linarith
    have hE2 : Real.exp (-(decay₁ * ‖q‖)) ≤ Real.exp (-(dd * ‖q‖)) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_right hddle' hq0.le
      linarith
    have hA1 : Aa * (1 + ‖q‖) ^ Pp * Real.exp (-cc * ‖q‖) ≤ Aa * Kq * Real.exp (-(dd * ‖q‖)) := by
      calc Aa * (1 + ‖q‖) ^ Pp * Real.exp (-cc * ‖q‖)
          = Aa * ((1 + ‖q‖) ^ Pp * Real.exp (-(cc / 2) * ‖q‖)) * Real.exp (-(cc / 2) * ‖q‖) := by
            rw [hexpsplit]
            ring
        _ ≤ Aa * Kq * Real.exp (-(cc / 2) * ‖q‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKq' hAa.le) (Real.exp_pos _).le
        _ ≤ Aa * Kq * Real.exp (-(dd * ‖q‖)) := mul_le_mul_of_nonneg_left hE1 (mul_nonneg hAa.le hKq0.le)
    have hsplitN : incrJet P upper ε α q (additiveAComplexBoundedCLM C w) -
          ∑ k ∈ Finset.range J, (iteratedDeriv α (fun z => innerFormal k z w) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k =
        (incrJet P upper ε α q (additiveAComplexBoundedCLM C w) -
            incrTaylor P upper ε ‖q‖ α q (additiveAComplexBoundedCLM C w)) +
          (incrTaylor P upper ε ‖q‖ α q (additiveAComplexBoundedCLM C w) -
            ∑ k ∈ Finset.range J, (iteratedDeriv α (fun z => innerFormal k z w) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k) := by
      ring
    rw [hsplitN]
    calc _ ≤ ‖incrJet P upper ε α q (additiveAComplexBoundedCLM C w) -
              incrTaylor P upper ε ‖q‖ α q (additiveAComplexBoundedCLM C w)‖ +
            ‖incrTaylor P upper ε ‖q‖ α q (additiveAComplexBoundedCLM C w) -
              ∑ k ∈ Finset.range J, (iteratedDeriv α (fun z => innerFormal k z w) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k‖ :=
          norm_add_le _ _
      _ ≤ Aa * Kq * Real.exp (-(dd * ‖q‖)) + constant₁ / ρ ^ α * Real.exp (-(dd * ‖q‖)) := by
          apply add_le_add
          · exact hJT.trans hA1
          · calc _ ≤ constant₁ * Real.exp (-(decay₁ * ‖q‖)) / ρ ^ α := hTS
              _ = constant₁ / ρ ^ α * Real.exp (-(decay₁ * ‖q‖)) := by ring
              _ ≤ constant₁ / ρ ^ α * Real.exp (-(dd * ‖q‖)) :=
                  mul_le_mul_of_nonneg_left hE2 (div_nonneg hconst₁.le (pow_nonneg hρpos.le α))
      _ = (Aa * Kq + constant₁ / ρ ^ α) * Real.exp (-(dd * ‖q‖)) := by ring

end Hilbert16.AdditiveA
