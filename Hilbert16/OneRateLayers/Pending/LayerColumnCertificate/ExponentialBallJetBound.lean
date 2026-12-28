import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
/-! # Logarithmic jet bounds on exponential-radius balls -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

/-- Apply complexIndependentJet_bound_of_ball at the center with
δ = ε * exp (-c*s) / (N+1). Raise the norm bound to max 1 M and the reciprocal
radius to max 1 (N+1)/ε. The logarithm of the Cauchy bound is at most
log (max 1 M) + N * log ((N+1)/ε) + (N+1)*c*s.
Take K to dominate the constant and slope; ε ≤ 1 ensures the Cauchy ratio is
at least one. Source: `04-calculus.tex:90–158,245–313`. -/
theorem exists_expBall_logJetBound {d : ℕ} (N : ℕ) (ε M c : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hM : 0 ≤ M) (hc : 0 ≤ c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 ≤ s →
      ∀ (f : ComplexSpace d → ℂ) (x₀ : ComplexSpace d),
        AnalyticOnNhd ℂ f (Metric.ball x₀ (ε * Real.exp (-(c * s)))) →
        (∀ x ∈ Metric.ball x₀ (ε * Real.exp (-(c * s))),
          ‖f x‖ ≤ M * Real.exp (c * s)) →
        ∀ w : List (ComplexDerivativeSlot d), w.length ≤ N →
          logPlusNorm (complexIndependentJet w f x₀) ≤ K * s + K := by
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hNne : (N : ℝ) + 1 ≠ 0 := hNpos.ne'
  have hεne : ε ≠ 0 := hε.ne'
  have hq1 : (1 : ℝ) ≤ ((N : ℝ) + 1) / ε := by
    rw [le_div_iff₀ hε]
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hlogM : 0 ≤ Real.log (max 1 M) := Real.log_nonneg (le_max_left _ _)
  have hlogq : 0 ≤ Real.log (((N : ℝ) + 1) / ε) := Real.log_nonneg hq1
  have hA : 0 ≤ Real.log (max 1 M) + (N : ℝ) * Real.log (((N : ℝ) + 1) / ε) :=
    add_nonneg hlogM (mul_nonneg (Nat.cast_nonneg N) hlogq)
  have hB : 0 ≤ ((N : ℝ) + 1) * c := mul_nonneg hNpos.le hc
  refine ⟨Real.log (max 1 M) + (N : ℝ) * Real.log (((N : ℝ) + 1) / ε)
      + ((N : ℝ) + 1) * c, add_nonneg hA hB, ?_⟩
  intro s hs f x₀ hana hbnd w hw
  set R : ℝ := ε * Real.exp (-(c * s)) with hRdef
  have hRpos : 0 < R := mul_pos hε (Real.exp_pos _)
  set δ : ℝ := R / ((N : ℝ) + 1) with hδdef
  have hδpos : 0 < δ := div_pos hRpos hNpos
  have hRδ : R = ((N : ℝ) + 1) * δ := by
    rw [hδdef]
    field_simp
  have hL : (w.length : ℝ) ≤ (N : ℝ) := by exact_mod_cast hw
  have hLδ : (w.length : ℝ) * δ ≤ (N : ℝ) * δ :=
    mul_le_mul_of_nonneg_right hL hδpos.le
  have hmem : x₀ ∈ Metric.ball x₀ (R - (w.length : ℝ) * δ) := by
    rw [Metric.mem_ball, dist_self]
    linarith
  have hcb := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball
    hana hbnd w hδpos hmem
  set q : ℝ := ((N : ℝ) + 1) / ε * Real.exp (c * s) with hqdef
  have hexppos : 0 < Real.exp (c * s) := Real.exp_pos _
  have hexpne : Real.exp (c * s) ≠ 0 := hexppos.ne'
  have hinv : δ⁻¹ = q := by
    rw [hδdef, hRdef, hqdef, Real.exp_neg]
    field_simp
  have hexp1 : 1 ≤ Real.exp (c * s) := Real.one_le_exp (mul_nonneg hc hs)
  have hq1' : 1 ≤ q := by
    rw [hqdef]
    exact one_le_mul_of_one_le_of_one_le hq1 hexp1
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq1'
  have hmpos : 0 < max 1 M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hdiv : M * Real.exp (c * s) / δ ^ w.length
      = M * Real.exp (c * s) * q ^ w.length := by
    rw [div_eq_mul_inv, ← inv_pow, hinv]
  have hcb2 : ‖complexIndependentJet w f x₀‖
      ≤ M * Real.exp (c * s) * q ^ w.length := by
    rw [← hdiv]
    exact hcb
  have hpowle : q ^ w.length ≤ q ^ N := pow_le_pow_right₀ hq1' hw
  have hmpow : 0 ≤ M * Real.exp (c * s) := mul_nonneg hM hexppos.le
  have hnorm : ‖complexIndependentJet w f x₀‖
      ≤ max 1 M * Real.exp (c * s) * q ^ N := by
    calc ‖complexIndependentJet w f x₀‖
        ≤ M * Real.exp (c * s) * q ^ w.length := hcb2
      _ ≤ M * Real.exp (c * s) * q ^ N := mul_le_mul_of_nonneg_left hpowle hmpow
      _ ≤ max 1 M * Real.exp (c * s) * q ^ N :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hexppos.le)
            (pow_nonneg hq0.le _)
  have hT1 : 1 ≤ max 1 M * Real.exp (c * s) * q ^ N :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hexp1)
      (one_le_pow₀ hq1')
  have hmax : max 1 ‖complexIndependentJet w f x₀‖
      ≤ max 1 M * Real.exp (c * s) * q ^ N :=
    max_le hT1 hnorm
  have hpos : 0 < max 1 ‖complexIndependentJet w f x₀‖ :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have hlogq' : Real.log q = Real.log (((N : ℝ) + 1) / ε) + c * s := by
    rw [hqdef, Real.log_mul (div_pos hNpos hε).ne' hexppos.ne', Real.log_exp]
  have hlogT : Real.log (max 1 M * Real.exp (c * s) * q ^ N)
      = Real.log (max 1 M) + (N : ℝ) * Real.log (((N : ℝ) + 1) / ε)
        + ((N : ℝ) + 1) * c * s := by
    rw [Real.log_mul (mul_pos hmpos hexppos).ne' (pow_pos hq0 N).ne',
      Real.log_mul hmpos.ne' hexppos.ne', Real.log_exp, Real.log_pow, hlogq']
    ring
  have hfin := Real.log_le_log hpos hmax
  rw [hlogT] at hfin
  show Real.log (max 1 ‖complexIndependentJet w f x₀‖) ≤ _
  nlinarith [mul_nonneg hA hs, hB, hfin]

end Hilbert16.OneRateLayers
