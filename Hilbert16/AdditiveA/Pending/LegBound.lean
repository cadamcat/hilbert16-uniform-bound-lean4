import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.AdditiveA.LateralPaths
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-! # The exponential kernel along one admissible leg -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set MeasureTheory

/- Proof sketch. Put `d = p' - p`, `γ τ = p + τ d`, `λ = ε k`. By `hH` along the segment and
`HasDerivAt.comp` with `τ ↦ γ τ`, `τ ↦ H (γ τ)` has derivative `exp (-λ γ τ) h (γ τ) d`,
continuous on `[0, 1]` (`hh`, segment in `Ω`); `intervalIntegral.integral_eq_sub_of_hasDerivAt`
gives `H p' - H p = ∫₀¹ exp (-λ γ τ) h (γ τ) d`. Multiply by `exp (λ w)` and bound the norm by
`∫₀¹ exp (λ re (w - γ τ)) M ‖d‖` (`Complex.norm_exp`, `intervalIntegral.norm_integral_le_of_norm_le`).
First kind of leg: `λ re (w - γ τ) = k ε re (w - p') + k (1 - τ) ε re d` with `ε re d = -|re d|`,
so the integral is at most `exp (3k/32) M 4 |re d| ∫₀¹ exp (-k (1 - τ) |re d|) dτ
≤ 4 exp (3k/32) M / k` (if `re d = 0` then `d = 0`). Second kind: the integrand is at most
`exp (3k/32) M`, so the bound is `(3/32) exp (3k/32) M ≤ 4 exp (k/8) M / k`, using
`3 k / 32 ≤ 4 exp (k / 32)` (`Real.add_one_le_exp`). In both cases
`exp (3k/32) ≤ exp (k/8)`. -/
private lemma hasDerivAt_segment (p d : ℂ) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => p + (τ : ℂ) * d) d τ := by
  have h1 : HasDerivAt (fun z : ℂ => z * d) d (τ : ℂ) := hasDerivAt_mul_const d
  have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) * d) d τ := HasDerivAt.comp_ofReal h1
  exact (hasDerivAt_const_add_iff p).mpr h2

private lemma hasDerivAt_H_segment {Ω : Set ℂ} {h H : ℂ → ℂ} {ε k : ℝ}
    (hH : ∀ w ∈ Ω, HasDerivAt H (Complex.exp (-((ε * k : ℝ) : ℂ) * w) * h w) w)
    {p p' : ℂ} (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, p + (τ : ℂ) * (p' - p) ∈ Ω)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun τ : ℝ => H (p + (τ : ℂ) * (p' - p)))
      (Complex.exp (-((ε * k : ℝ) : ℂ) * (p + (τ : ℂ) * (p' - p))) *
        h (p + (τ : ℂ) * (p' - p)) * (p' - p)) τ := by
  let d := p' - p
  have hγ := hasDerivAt_segment p d τ
  have hmem : p + (τ : ℂ) * d ∈ Ω := hseg τ hτ
  have hH_at := hH (p + (τ : ℂ) * d) hmem
  have hF := HasDerivAt.complexToReal_fderiv hH_at
  have hcomp := HasFDerivAt.comp_hasDerivAt τ hF hγ
  exact hcomp

private lemma short_leg_real_bound (k M : ℝ) (hk : 1 ≤ k) (hM : 0 ≤ M) :
    (3 / 32 : ℝ) * Real.exp (k * (3 / 32)) * M ≤ 4 * Real.exp (k / 8) * M / k := by
  have hk0 : 0 < k := by linarith
  have hsplit : k / 8 = k * (3 / 32) + k / 32 := by ring
  have hexp : Real.exp (k / 8) = Real.exp (k * (3 / 32)) * Real.exp (k / 32) := by
    rw [hsplit, Real.exp_add]
  have hlin : k * (3 / 32) ≤ 4 * Real.exp (k / 32) := by
    have h1 := Real.add_one_le_exp (k / 32)
    calc k * (3 / 32) ≤ 4 * (k / 32 + 1) := by linarith
    _ ≤ 4 * Real.exp (k / 32) := by linarith
  have hpos : 0 < Real.exp (k * (3 / 32)) := Real.exp_pos _
  have hstep1 : (3 / 32 : ℝ) * Real.exp (k * (3 / 32)) ≤ 4 * Real.exp (k / 8) / k := by
    rw [hexp]
    rw [le_div_iff₀ hk0]
    calc (3 / 32 : ℝ) * Real.exp (k * (3 / 32)) * k
      _ = (k * (3 / 32)) * Real.exp (k * (3 / 32)) := by ring
      _ ≤ (4 * Real.exp (k / 32)) * Real.exp (k * (3 / 32)) := by
        exact mul_le_mul_of_nonneg_right hlin hpos.le
      _ = 4 * (Real.exp (k * (3 / 32)) * Real.exp (k / 32)) := by ring
  calc (3 / 32 : ℝ) * Real.exp (k * (3 / 32)) * M
    _ ≤ (4 * Real.exp (k / 8) / k) * M := mul_le_mul_of_nonneg_right hstep1 hM
    _ = 4 * Real.exp (k / 8) * M / k := by ring

private lemma integral_exp_decay_le (u : ℝ) :
    ∫ τ in (0 : ℝ)..1, u * Real.exp (u * (τ - 1)) ≤ 1 := by
  have hd : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ => Real.exp (u * (τ - 1))) (u * Real.exp (u * (τ - 1))) τ := by
    intro τ _
    have hsub : HasDerivAt (fun τ => τ - 1) 1 τ :=
      (hasDerivAt_sub_const_iff 1).mpr (hasDerivAt_id' τ)
    have h1 : HasDerivAt (fun τ => u * (τ - 1)) u τ := by
      simpa using HasDerivAt.const_mul u hsub
    have hexp := HasDerivAt.exp h1
    rw [mul_comm] at hexp
    exact hexp
  have hint : IntervalIntegrable (fun τ => u * Real.exp (u * (τ - 1))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    apply Continuous.continuousOn
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [hFTC]
  have h0 : 0 ≤ Real.exp (u * (0 - 1)) := (Real.exp_pos _).le
  simp only [sub_self, mul_zero, Real.exp_zero]
  linarith

private lemma eps_mul_re_eq_neg_abs (ε : ℝ) (hε : ε = -1 ∨ ε = 1) (x : ℝ) (hx : ε * x ≤ 0) :
    ε * x = -|x| := by
  rcases hε with rfl | rfl
  · have : 0 ≤ x := by linarith
    rw [abs_of_nonneg this]
    ring
  · have : x ≤ 0 := by linarith
    rw [abs_of_nonpos this]
    ring

private lemma segment_re_identity (w p p' : ℂ) (τ ε : ℝ) :
    ε * (w - (p + (τ : ℂ) * (p' - p))).re =
      ε * (w - p').re + (1 - τ) * (ε * (p' - p).re) := by
  have : w - (p + (τ : ℂ) * (p' - p)) = (w - p') + ((1 - τ : ℝ) : ℂ) * (p' - p) := by
    push_cast; ring
  rw [this]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma norm_exp_mul_sub (ε k : ℝ) (w z : ℂ) :
    ‖Complex.exp (((ε * k : ℝ) : ℂ) * w) * Complex.exp (-((ε * k : ℝ) : ℂ) * z)‖ =
      Real.exp (k * (ε * (w - z).re)) := by
  have h1 : Complex.exp (((ε * k : ℝ) : ℂ) * w) * Complex.exp (-((ε * k : ℝ) : ℂ) * z) =
      Complex.exp (((ε * k : ℝ) : ℂ) * (w - z)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [h1, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma decay_leg_real_bound (k M r : ℝ) (hk : 1 ≤ k) (hM : 0 ≤ M) (_hr : 0 ≤ r) :
    4 * r * M * Real.exp (k * (3 / 32)) * (∫ τ in (0 : ℝ)..1, Real.exp ((k * r) * (τ - 1))) ≤
      4 * Real.exp (k / 8) * M / k := by
  have hk0 : 0 < k := by linarith
  have hu_int : (k * r) * (∫ τ in (0 : ℝ)..1, Real.exp ((k * r) * (τ - 1))) ≤ 1 := by
    have h := integral_exp_decay_le (k * r)
    have hint : IntervalIntegrable (fun τ => Real.exp ((k * r) * (τ - 1))) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      apply Continuous.continuousOn
      fun_prop
    rw [← intervalIntegral.integral_const_mul]
    exact h
  have hr_int : r * (∫ τ in (0 : ℝ)..1, Real.exp ((k * r) * (τ - 1))) ≤ 1 / k := by
    rw [le_div_iff₀ hk0]
    calc r * (∫ τ in (0 : ℝ)..1, Real.exp ((k * r) * (τ - 1))) * k
      _ = (k * r) * (∫ τ in (0 : ℝ)..1, Real.exp ((k * r) * (τ - 1))) := by ring
      _ ≤ 1 := hu_int
  have hexp_le : Real.exp (k * (3 / 32)) ≤ Real.exp (k / 8) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hpos_exp : 0 ≤ Real.exp (k * (3 / 32)) := (Real.exp_pos _).le
  have hstep1 : 4 * r * M * Real.exp (k * (3 / 32)) * (∫ τ in (0 : ℝ)..1, Real.exp ((k * r) * (τ - 1))) ≤
      4 * Real.exp (k * (3 / 32)) * M / k := by
    calc 4 * r * M * Real.exp (k * (3 / 32)) * (∫ τ in (0 : ℝ)..1, Real.exp ((k * r) * (τ - 1)))
      _ = (4 * M * Real.exp (k * (3 / 32))) * (r * (∫ τ in (0 : ℝ)..1, Real.exp ((k * r) * (τ - 1)))) := by ring
      _ ≤ (4 * M * Real.exp (k * (3 / 32))) * (1 / k) := by
        apply mul_le_mul_of_nonneg_left hr_int
        positivity
      _ = 4 * Real.exp (k * (3 / 32)) * M / k := by ring
  calc 4 * r * M * Real.exp (k * (3 / 32)) * (∫ τ in (0 : ℝ)..1, Real.exp ((k * r) * (τ - 1)))
    _ ≤ 4 * Real.exp (k * (3 / 32)) * M / k := hstep1
    _ ≤ 4 * Real.exp (k / 8) * M / k := by
      have : 0 ≤ 4 * M / k := by positivity
      calc 4 * Real.exp (k * (3 / 32)) * M / k
        _ = Real.exp (k * (3 / 32)) * (4 * M / k) := by ring
        _ ≤ Real.exp (k / 8) * (4 * M / k) := mul_le_mul_of_nonneg_right hexp_le this
        _ = 4 * Real.exp (k / 8) * M / k := by ring

private lemma integral_H_sub {Ω : Set ℂ} {h H : ℂ → ℂ} {k ε : ℝ}
    (hh : ContinuousOn h Ω)
    (hH : ∀ w ∈ Ω, HasDerivAt H (Complex.exp (-((ε * k : ℝ) : ℂ) * w) * h w) w)
    {p p' : ℂ} (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, p + (τ : ℂ) * (p' - p) ∈ Ω) :
    (∫ τ in (0 : ℝ)..1, Complex.exp (-((ε * k : ℝ) : ℂ) * (p + (τ : ℂ) * (p' - p))) *
      h (p + (τ : ℂ) * (p' - p)) * (p' - p)) = H p' - H p := by
  let d := p' - p
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ => H (p + (τ : ℂ) * d))
        (Complex.exp (-((ε * k : ℝ) : ℂ) * (p + (τ : ℂ) * d)) *
          h (p + (τ : ℂ) * d) * d) τ := by
    rw [uIcc_of_le zero_le_one]
    intro τ hτ
    exact hasDerivAt_H_segment hH hseg hτ
  have hγ_cont : Continuous (fun τ : ℝ => p + (τ : ℂ) * d) := by fun_prop
  have hh_cont : ContinuousOn (fun τ : ℝ => h (p + (τ : ℂ) * d)) (Icc 0 1) :=
    hh.comp hγ_cont.continuousOn hseg
  have hexp_cont : Continuous (fun τ : ℝ => Complex.exp (-((ε * k : ℝ) : ℂ) * (p + (τ : ℂ) * d))) := by
    fun_prop
  have hf_cont : ContinuousOn (fun τ : ℝ =>
      Complex.exp (-((ε * k : ℝ) : ℂ) * (p + (τ : ℂ) * d)) *
        h (p + (τ : ℂ) * d) * d) (Icc 0 1) :=
    (hexp_cont.continuousOn.mul hh_cont).mul continuousOn_const
  have hint : IntervalIntegrable (fun τ : ℝ =>
      Complex.exp (-((ε * k : ℝ) : ℂ) * (p + (τ : ℂ) * d)) *
        h (p + (τ : ℂ) * d) * d) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one hf_cont
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h1 : p + ((1 : ℝ) : ℂ) * d = p' := by push_cast; ring
  have h0 : p + ((0 : ℝ) : ℂ) * d = p := by push_cast; ring
  rw [h1, h0] at hFTC
  exact hFTC

/-- Along an admissible leg inside `Ω`, a primitive of `exp (-ε k w) h` changes by at
most `4 e ^ (k / 8) M / k` after multiplication by `exp (ε k w)`.
Source: `06-additive.tex:206–234`. -/
theorem lateral_leg_bound {Ω : Set ℂ} {h H : ℂ → ℂ} {M k ε : ℝ} (hk : 1 ≤ k)
    (hε : ε = -1 ∨ ε = 1) (hh : ContinuousOn h Ω) (hM : ∀ w ∈ Ω, ‖h w‖ ≤ M)
    (hH : ∀ w ∈ Ω, HasDerivAt H (Complex.exp (-((ε * k : ℝ) : ℂ) * w) * h w) w)
    {w p p' : ℂ} (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, p + (τ : ℂ) * (p' - p) ∈ Ω)
    (hleg : LateralLeg ε w p p') :
    ‖Complex.exp (((ε * k : ℝ) : ℂ) * w) * (H p' - H p)‖ ≤ 4 * Real.exp (k / 8) * M / k := by
  let d := p' - p
  let lam : ℂ := ((ε * k : ℝ) : ℂ)
  have hp : p ∈ Ω := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p hp)
  have hk0 : 0 ≤ k := by linarith
  have hFTC := integral_H_sub hh hH hseg
  rw [← hFTC]
  rw [← intervalIntegral.integral_const_mul]
  let F : ℝ → ℂ := fun τ =>
    Complex.exp (lam * w) *
      (Complex.exp (-lam * (p + (τ : ℂ) * d)) * h (p + (τ : ℂ) * d) * d)
  have hF_norm : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖F τ‖ ≤ Real.exp (k * (ε * (w - (p + (τ : ℂ) * d)).re)) * M * ‖d‖ := by
    intro τ hτ
    dsimp [F]
    have h_assoc : Complex.exp (lam * w) *
        (Complex.exp (-lam * (p + (τ : ℂ) * d)) * h (p + (τ : ℂ) * d) * d) =
        (Complex.exp (lam * w) * Complex.exp (-lam * (p + (τ : ℂ) * d))) *
          (h (p + (τ : ℂ) * d) * d) := by ring
    rw [h_assoc, norm_mul]
    rw [norm_exp_mul_sub ε k w (p + (τ : ℂ) * d)]
    rw [norm_mul]
    have h1 : ‖h (p + (τ : ℂ) * d)‖ ≤ M := hM _ (hseg τ hτ)
    have h2 : 0 ≤ Real.exp (k * (ε * (w - (p + (τ : ℂ) * d)).re)) := (Real.exp_pos _).le
    have h3 : 0 ≤ ‖d‖ := norm_nonneg _
    have h4 : ‖h (p + (τ : ℂ) * d)‖ * ‖d‖ ≤ M * ‖d‖ := mul_le_mul_of_nonneg_right h1 h3
    calc Real.exp (k * (ε * (w - (p + (τ : ℂ) * d)).re)) * (‖h (p + (τ : ℂ) * d)‖ * ‖d‖)
      _ ≤ Real.exp (k * (ε * (w - (p + (τ : ℂ) * d)).re)) * (M * ‖d‖) :=
        mul_le_mul_of_nonneg_left h4 h2
      _ = Real.exp (k * (ε * (w - (p + (τ : ℂ) * d)).re)) * M * ‖d‖ := by ring
  rcases hleg with (⟨hεd, hd4, hw32⟩ | ⟨hd32, hwt⟩)
  · set r := |d.re| with hrdef
    have hr : 0 ≤ r := abs_nonneg _
    have hεd_eq : ε * d.re = -r := eps_mul_re_eq_neg_abs ε hε d.re hεd
    have hbound_τ : ∀ τ ∈ Icc (0 : ℝ) 1,
        Real.exp (k * (ε * (w - (p + (τ : ℂ) * d)).re)) * M * ‖d‖ ≤
          4 * r * M * Real.exp (k * (3 / 32)) * Real.exp ((k * r) * (τ - 1)) := by
      intro τ hτ
      have hid := segment_re_identity w p p' τ ε
      have hterm2 : (1 - τ) * (ε * d.re) = r * (τ - 1) := by
        rw [hεd_eq]
        ring
      have hre_le : ε * (w - (p + (τ : ℂ) * d)).re ≤ 3 / 32 + r * (τ - 1) := by
        rw [hid, hterm2]
        linarith
      have hkre_le : k * (ε * (w - (p + (τ : ℂ) * d)).re) ≤ k * (3 / 32) + (k * r) * (τ - 1) := by
        calc k * (ε * (w - (p + (τ : ℂ) * d)).re)
          _ ≤ k * (3 / 32 + r * (τ - 1)) := mul_le_mul_of_nonneg_left hre_le hk0
          _ = k * (3 / 32) + (k * r) * (τ - 1) := by ring
      have hexp_le : Real.exp (k * (ε * (w - (p + (τ : ℂ) * d)).re)) ≤
          Real.exp (k * (3 / 32)) * Real.exp ((k * r) * (τ - 1)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr hkre_le
      have hstep1 : Real.exp (k * (ε * (w - (p + (τ : ℂ) * d)).re)) * M ≤
          Real.exp (k * (3 / 32)) * Real.exp ((k * r) * (τ - 1)) * M :=
        mul_le_mul_of_nonneg_right hexp_le hM0
      calc Real.exp (k * (ε * (w - (p + (τ : ℂ) * d)).re)) * M * ‖d‖
        _ ≤ (Real.exp (k * (3 / 32)) * Real.exp ((k * r) * (τ - 1)) * M) * (4 * r) := by
          apply mul_le_mul hstep1 hd4 (norm_nonneg _)
          positivity
        _ = 4 * r * M * Real.exp (k * (3 / 32)) * Real.exp ((k * r) * (τ - 1)) := by ring
    let g : ℝ → ℝ := fun τ =>
      4 * r * M * Real.exp (k * (3 / 32)) * Real.exp ((k * r) * (τ - 1))
    have hg_int : IntervalIntegrable g volume 0 1 := by
      apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      apply Continuous.continuousOn
      dsimp [g]
      fun_prop
    have hle_ae : ∀ᵐ τ, τ ∈ Ioc (0 : ℝ) 1 → ‖F τ‖ ≤ g τ := by
      apply Filter.Eventually.of_forall
      intro τ hτ
      have hτ_icc : τ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hτ
      exact (hF_norm τ hτ_icc).trans (hbound_τ τ hτ_icc)
    have h_int_le := intervalIntegral.norm_integral_le_of_norm_le zero_le_one hle_ae hg_int
    have hg_eval : (∫ τ in (0 : ℝ)..1, g τ) =
        4 * r * M * Real.exp (k * (3 / 32)) * (∫ τ in (0 : ℝ)..1, Real.exp ((k * r) * (τ - 1))) := by
      dsimp [g]
      rw [← intervalIntegral.integral_const_mul]
    rw [hg_eval] at h_int_le
    exact h_int_le.trans (decay_leg_real_bound k M r hk hM0 hr)
  · set C := (3 / 32 : ℝ) * Real.exp (k * (3 / 32)) * M
    let g2 : ℝ → ℝ := fun _ => C
    have hg2_int : IntervalIntegrable g2 volume 0 1 := intervalIntegrable_const
    have hle_ae : ∀ᵐ τ, τ ∈ Ioc (0 : ℝ) 1 → ‖F τ‖ ≤ g2 τ := by
      apply Filter.Eventually.of_forall
      intro τ hτ
      have hτ_icc : τ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hτ
      have h1 := hF_norm τ hτ_icc
      have hwt_τ : ε * (w - (p + (τ : ℂ) * d)).re ≤ 3 / 32 := hwt τ hτ_icc
      have hkre : k * (ε * (w - (p + (τ : ℂ) * d)).re) ≤ k * (3 / 32) :=
        mul_le_mul_of_nonneg_left hwt_τ hk0
      have hexp : Real.exp (k * (ε * (w - (p + (τ : ℂ) * d)).re)) ≤ Real.exp (k * (3 / 32)) :=
        Real.exp_le_exp.mpr hkre
      have hstep1 : Real.exp (k * (ε * (w - (p + (τ : ℂ) * d)).re)) * M ≤ Real.exp (k * (3 / 32)) * M :=
        mul_le_mul_of_nonneg_right hexp hM0
      calc ‖F τ‖ ≤ Real.exp (k * (ε * (w - (p + (τ : ℂ) * d)).re)) * M * ‖d‖ := h1
        _ ≤ (Real.exp (k * (3 / 32)) * M) * (3 / 32) := by
          apply mul_le_mul hstep1 hd32 (norm_nonneg _)
          positivity
        _ = g2 τ := by dsimp [g2, C]; ring
    have h_int_le := intervalIntegral.norm_integral_le_of_norm_le zero_le_one hle_ae hg2_int
    have hg2_eval : (∫ τ in (0 : ℝ)..1, g2 τ) = C := by
      dsimp [g2]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    rw [hg2_eval] at h_int_le
    exact h_int_le.trans (short_leg_real_bound k M hk hM0)

end Hilbert16.AdditiveA
