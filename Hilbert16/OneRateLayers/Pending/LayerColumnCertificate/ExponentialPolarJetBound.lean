import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.OneRateLayers.Pending.PolarizedJetBound
/-! # Logarithmic jets of diagonal restrictions on exponential-radius bidisks -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

/-- The same logarithmic Cauchy computation as for an analytic function, using
complexIndependentJet_bound_of_polarization with δ = ε * exp (-c*s)/(N+1).
The jet norm is at most max 1 M * exp (c*s) * (2*(N+1)/ε * exp(c*s))^N.
Take K to dominate log(max 1 M) + N*log(2*(N+1)/ε) and (N+1)*c.
Source: `07-regular.tex:528–557`; `04-calculus.tex:90–158,245–313`. -/
theorem exists_expPolarBall_logJetBound {d : ℕ} (N : ℕ) (ε M c : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hM : 0 ≤ M) (hc : 0 ≤ c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 ≤ s →
      ∀ (f : ComplexSpace d → ℂ) (G : ComplexSpace d × ComplexSpace d → ℂ)
        (x₀ : ComplexSpace d),
        AnalyticOnNhd ℂ G (Metric.ball (x₀, star x₀) (ε * Real.exp (-(c * s)))) →
        (∀ x ∈ Metric.ball x₀ (ε * Real.exp (-(c * s))), f x = G (x, star x)) →
        (∀ p ∈ Metric.ball (x₀, star x₀) (ε * Real.exp (-(c * s))),
          ‖G p‖ ≤ M * Real.exp (c * s)) →
        ∀ w : List (ComplexDerivativeSlot d), w.length ≤ N →
          logPlusNorm (complexIndependentJet w f x₀) ≤ K * s + K := by
  -- δ = ε e^{-c s}/(N+1), so (2/δ)^N = (2(N+1)/ε)^N e^{N c s}.
  -- log⁺ of the polarized Cauchy bound is then at most A + B s.
  let base : ℝ := 2 * ((N : ℝ) + 1) / ε
  have hbase_pos : 0 < base := by
    have hnum : 0 < 2 * ((N : ℝ) + 1) := by
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      positivity
    exact div_pos hnum hε
  have hbase_one : 1 ≤ base := by
    have htwo : (2 : ℝ) ≤ base := by
      rw [le_div_iff₀ hε]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        linarith
      nlinarith [hε₁]
    linarith
  let A : ℝ := Real.log (max 1 M) + (N : ℝ) * Real.log base
  let B : ℝ := ((N : ℝ) + 1) * c
  let K : ℝ := A + B
  have hA0 : 0 ≤ A := by
    have hlogM : 0 ≤ Real.log (max 1 M) := Real.log_nonneg (le_max_left _ _)
    have hlogb : 0 ≤ Real.log base := Real.log_nonneg hbase_one
    exact add_nonneg hlogM (mul_nonneg (Nat.cast_nonneg N) hlogb)
  have hB0 : 0 ≤ B := by
    have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      linarith
    exact mul_nonneg hN1 hc
  refine ⟨K, add_nonneg hA0 hB0, ?_⟩
  intro s hs f G x₀ hG hf hGb w hw
  let R : ℝ := ε * Real.exp (-(c * s))
  let δ : ℝ := R / ((N : ℝ) + 1)
  let Mb : ℝ := M * Real.exp (c * s)
  have hRpos : 0 < R := mul_pos hε (Real.exp_pos _)
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith
  have hδ : 0 < δ := div_pos hRpos hN1pos
  have hcs : 0 ≤ c * s := mul_nonneg hc hs
  have hRle : R ≤ 1 := by
    have hexp : Real.exp (-(c * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    calc R = ε * Real.exp (-(c * s)) := rfl
      _ ≤ 1 * 1 := mul_le_mul hε₁ hexp (Real.exp_nonneg _) zero_le_one
      _ = 1 := by norm_num
  have hδle1 : δ ≤ 1 := by
    have hδleR : δ ≤ R := by
      rw [div_le_iff₀ hN1pos]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        linarith
      calc R = R * 1 := (mul_one _).symm
        _ ≤ R * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left hN1 hRpos.le
    exact hδleR.trans hRle
  have hratio : (1 : ℝ) ≤ 2 / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have hlenδ : w.length * δ < R := by
    have hlen : (w.length : ℝ) ≤ N := by exact_mod_cast hw
    have hmul : w.length * δ ≤ (N : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hlen hδ.le
    have hNδ : (N : ℝ) * δ < R := by
      have hfrac : (N : ℝ) / ((N : ℝ) + 1) < 1 :=
        (div_lt_one hN1pos).2 (by linarith)
      have hmulR : (N : ℝ) * δ = R * ((N : ℝ) / ((N : ℝ) + 1)) := by
        dsimp only [δ]
        field_simp
      rw [hmulR]
      calc R * ((N : ℝ) / ((N : ℝ) + 1)) < R * 1 :=
          mul_lt_mul_of_pos_left hfrac hRpos
        _ = R := mul_one _
    exact hmul.trans_lt hNδ
  have hG' : AnalyticOnNhd ℂ G (Metric.ball (x₀, star x₀) R) := by
    simpa [R] using hG
  have hf' : ∀ x ∈ Metric.ball x₀ R, f x = G (x, star x) := by
    simpa [R] using hf
  have hMbnd : ∀ p ∈ Metric.ball (x₀, star x₀) R, ‖G p‖ ≤ Mb := by
    simpa [R, Mb] using hGb
  have hjet := complexIndependentJet_bound_of_polarization hG' hf' hMbnd w hδ hlenδ
  have hpow : (2 / δ) ^ w.length ≤ (2 / δ) ^ N := pow_le_pow_right₀ hratio hw
  have hMb0 : 0 ≤ Mb := mul_nonneg hM (Real.exp_nonneg _)
  have hjetN : ‖complexIndependentJet w f x₀‖ ≤ Mb * (2 / δ) ^ N :=
    hjet.trans (mul_le_mul_of_nonneg_left hpow hMb0)
  have hQpos : 0 < (2 / δ) ^ N := pow_pos (div_pos (by norm_num) hδ) _
  have hmaxle : max 1 ‖complexIndependentJet w f x₀‖ ≤
      max 1 Mb * (2 / δ) ^ N := by
    refine max_le ?_ ?_
    · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hratio)
    · exact hjetN.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hQpos.le)
  have hApos : 0 < max 1 Mb := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hlogPlus : logPlusNorm (complexIndependentJet w f x₀) ≤
      Real.log (max 1 Mb) + (N : ℝ) * Real.log (2 / δ) := by
    rw [logPlusNorm]
    have hlog := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left (1 : ℝ) _)) hmaxle
    rw [Real.log_mul hApos.ne' hQpos.ne', Real.log_pow] at hlog
    exact hlog
  have hlogMb : Real.log (max 1 Mb) ≤ Real.log (max 1 M) + c * s := by
    have hle : max 1 Mb ≤ max 1 M * Real.exp (c * s) := by
      refine max_le ?_ ?_
      · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_exp hcs)
      · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
    have hMpos : 0 < max 1 M := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc Real.log (max 1 Mb)
        ≤ Real.log (max 1 M * Real.exp (c * s)) := Real.log_le_log (by positivity) hle
      _ = Real.log (max 1 M) + c * s := by
          rw [Real.log_mul hMpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h2δ : 2 / δ = base * Real.exp (c * s) := by
    have hstep1 : 2 / δ = 2 * ((N : ℝ) + 1) / R := by
      rw [show δ = R / ((N : ℝ) + 1) from rfl,
        div_eq_mul_inv (2 : ℝ) (R / ((N : ℝ) + 1)), inv_div R ((N : ℝ) + 1)]
      exact (mul_div_assoc 2 ((N : ℝ) + 1) R).symm
    have hstep2 : 2 * ((N : ℝ) + 1) / R = base / Real.exp (-(c * s)) := by
      rw [show R = ε * Real.exp (-(c * s)) from rfl,
        show base = 2 * ((N : ℝ) + 1) / ε from rfl]
      exact (div_div (2 * ((N : ℝ) + 1)) ε (Real.exp (-(c * s)))).symm
    have hstep3 : base / Real.exp (-(c * s)) = base * Real.exp (c * s) := by
      rw [div_eq_mul_inv, Real.exp_neg (c * s), inv_inv]
    exact hstep1.trans (hstep2.trans hstep3)
  have hlog2 : Real.log (2 / δ) = Real.log base + c * s := by
    rw [h2δ, Real.log_mul hbase_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  calc logPlusNorm (complexIndependentJet w f x₀)
      ≤ Real.log (max 1 Mb) + (N : ℝ) * Real.log (2 / δ) := hlogPlus
    _ ≤ Real.log (max 1 M) + c * s + (N : ℝ) * Real.log (2 / δ) := by
        linarith [hlogMb]
    _ = Real.log (max 1 M) + c * s + (N : ℝ) * (Real.log base + c * s) := by
        rw [hlog2]
    _ = A + B * s := by
        dsimp only [A, B]
        ring
    _ ≤ K * s + K := by
        dsimp only [K]
        have hAs : 0 ≤ A * s := mul_nonneg hA0 hs
        linarith [hAs, hB0]

end Hilbert16.OneRateLayers
