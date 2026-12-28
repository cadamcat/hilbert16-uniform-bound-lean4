import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! # The primitive of a weighted forcing along one segment -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set MeasureTheory

/- Proof sketch. As `Hilbert16/AdditiveA/Pending/LegBound.lean` (`hasDerivAt_segment`,
`hasDerivAt_H_segment`): with `γ τ = p + τ (p' - p)`, `τ ↦ H (γ τ)` has derivative
`exp (Φ (γ τ)) f (γ τ) (p' - p)` on `[0,1]` (`HasDerivAt.complexToReal_fderiv`,
`HasFDerivAt.comp_hasDerivAt`), continuous there (`hcont` and the segment in `Ω`), so
`intervalIntegral.integral_eq_sub_of_hasDerivAt` gives `H p' - H p = ∫₀¹ …`. Multiply by
`exp (-z)` inside the integral (`intervalIntegral.integral_const_mul`), write
`exp (-z) * exp (Φ ζ) = exp (Φ ζ - z)` (`Complex.exp_sub`), and bound the norm by
`∫₀¹ g τ ‖p' - p‖` (`intervalIntegral.norm_integral_le_of_norm_le`, `hg`, `hg_cont`). -/
private lemma hasDerivAt_segment (p d : ℂ) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => p + (τ : ℂ) * d) d τ := by
  have h1 : HasDerivAt (fun z : ℂ => z * d) d (τ : ℂ) := hasDerivAt_mul_const d
  have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) * d) d τ := HasDerivAt.comp_ofReal h1
  exact (hasDerivAt_const_add_iff p).mpr h2

private lemma hasDerivAt_H_segment {Ω : Set ℂ} {Φ f H : ℂ → ℂ}
    (hH : ∀ w ∈ Ω, HasDerivAt H (Complex.exp (Φ w) * f w) w)
    {p p' : ℂ} (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, p + (τ : ℂ) * (p' - p) ∈ Ω)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun τ : ℝ => H (p + (τ : ℂ) * (p' - p)))
      (Complex.exp (Φ (p + (τ : ℂ) * (p' - p))) *
        f (p + (τ : ℂ) * (p' - p)) * (p' - p)) τ := by
  let d := p' - p
  have hγ := hasDerivAt_segment p d τ
  have hmem : p + (τ : ℂ) * d ∈ Ω := hseg τ hτ
  have hH_at := hH (p + (τ : ℂ) * d) hmem
  have hF := HasDerivAt.complexToReal_fderiv hH_at
  have hcomp := HasFDerivAt.comp_hasDerivAt τ hF hγ
  exact hcomp

private lemma integral_H_sub {Ω : Set ℂ} {Φ f H : ℂ → ℂ}
    (hcont : ContinuousOn (fun w => Complex.exp (Φ w) * f w) Ω)
    (hH : ∀ w ∈ Ω, HasDerivAt H (Complex.exp (Φ w) * f w) w)
    {p p' : ℂ} (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, p + (τ : ℂ) * (p' - p) ∈ Ω) :
    (∫ τ in (0 : ℝ)..1, Complex.exp (Φ (p + (τ : ℂ) * (p' - p))) *
      f (p + (τ : ℂ) * (p' - p)) * (p' - p)) = H p' - H p := by
  let d := p' - p
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ => H (p + (τ : ℂ) * d))
        (Complex.exp (Φ (p + (τ : ℂ) * d)) *
          f (p + (τ : ℂ) * d) * d) τ := by
    rw [uIcc_of_le zero_le_one]
    intro τ hτ
    exact hasDerivAt_H_segment hH hseg hτ
  have hγ_cont : Continuous (fun τ : ℝ => p + (τ : ℂ) * d) := by fun_prop
  have hF_cont : ContinuousOn (fun τ : ℝ => Complex.exp (Φ (p + (τ : ℂ) * d)) * f (p + (τ : ℂ) * d)) (Icc 0 1) :=
    hcont.comp hγ_cont.continuousOn hseg
  have hint_cont : ContinuousOn (fun τ : ℝ =>
      Complex.exp (Φ (p + (τ : ℂ) * d)) * f (p + (τ : ℂ) * d) * d) (Icc 0 1) :=
    hF_cont.mul continuousOn_const
  have hint : IntervalIntegrable (fun τ : ℝ =>
      Complex.exp (Φ (p + (τ : ℂ) * d)) * f (p + (τ : ℂ) * d) * d) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one hint_cont
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h1 : p + ((1 : ℝ) : ℂ) * d = p' := by push_cast; ring
  have h0 : p + ((0 : ℝ) : ℂ) * d = p := by push_cast; ring
  rw [h1, h0] at hFTC
  exact hFTC

/-- If `H' = exp Φ · f` on a set containing a segment, then `exp (-z) (H p' - H p)` is bounded by
the length of the segment times the integral of any continuous bound of
`‖exp (Φ - z)‖ ‖f‖` along it. Source: `06-additive.tex:333–347`. -/
theorem residual_leg_integral {Ω : Set ℂ} {Φ f H : ℂ → ℂ}
    (hH : ∀ w ∈ Ω, HasDerivAt H (Complex.exp (Φ w) * f w) w)
    (hcont : ContinuousOn (fun w => Complex.exp (Φ w) * f w) Ω) {p p' : ℂ}
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, p + (τ : ℂ) * (p' - p) ∈ Ω) (z : ℂ) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 1))
    (hg : ∀ τ ∈ Icc (0 : ℝ) 1, ‖Complex.exp (Φ (p + (τ : ℂ) * (p' - p)) - z)‖ *
      ‖f (p + (τ : ℂ) * (p' - p))‖ ≤ g τ) :
    ‖Complex.exp (-z) * (H p' - H p)‖ ≤ ‖p' - p‖ * ∫ τ in (0 : ℝ)..1, g τ := by
  let d := p' - p
  have hFTC := integral_H_sub hcont hH hseg
  rw [← hFTC]
  rw [← intervalIntegral.integral_const_mul]
  have hF_norm : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖Complex.exp (-z) * (Complex.exp (Φ (p + (τ : ℂ) * d)) * f (p + (τ : ℂ) * d) * d)‖ ≤
        ‖d‖ * g τ := by
    intro τ hτ
    have hid : Complex.exp (-z) * (Complex.exp (Φ (p + (τ : ℂ) * d)) * f (p + (τ : ℂ) * d) * d) =
        (Complex.exp (Φ (p + (τ : ℂ) * d) - z) * f (p + (τ : ℂ) * d)) * d := by
      have hexp : Complex.exp (-z) * Complex.exp (Φ (p + (τ : ℂ) * d)) =
          Complex.exp (Φ (p + (τ : ℂ) * d) - z) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      calc Complex.exp (-z) * (Complex.exp (Φ (p + (τ : ℂ) * d)) * f (p + (τ : ℂ) * d) * d)
        _ = (Complex.exp (-z) * Complex.exp (Φ (p + (τ : ℂ) * d))) * f (p + (τ : ℂ) * d) * d := by ring
        _ = (Complex.exp (Φ (p + (τ : ℂ) * d) - z) * f (p + (τ : ℂ) * d)) * d := by rw [hexp]
    rw [hid]
    rw [norm_mul, norm_mul]
    have h1 := hg τ hτ
    have h2 : 0 ≤ ‖d‖ := norm_nonneg d
    calc ‖Complex.exp (Φ (p + (τ : ℂ) * d) - z)‖ * ‖f (p + (τ : ℂ) * d)‖ * ‖d‖
      _ ≤ g τ * ‖d‖ := mul_le_mul_of_nonneg_right h1 h2
      _ = ‖d‖ * g τ := mul_comm (g τ) ‖d‖
  let G : ℝ → ℝ := fun τ => ‖d‖ * g τ
  have hG_int : IntervalIntegrable G volume 0 1 :=
    (continuousOn_const.mul hg_cont).intervalIntegrable_of_Icc zero_le_one
  have hle_ae : ∀ᵐ τ, τ ∈ Ioc (0 : ℝ) 1 →
      ‖Complex.exp (-z) * (Complex.exp (Φ (p + (τ : ℂ) * d)) * f (p + (τ : ℂ) * d) * d)‖ ≤
        G τ := by
    apply Filter.Eventually.of_forall
    intro τ hτ
    exact hF_norm τ (Ioc_subset_Icc_self hτ)
  have h_int_le := intervalIntegral.norm_integral_le_of_norm_le zero_le_one hle_ae hG_int
  have hG_eval : (∫ τ in (0 : ℝ)..1, G τ) = ‖d‖ * ∫ τ in (0 : ℝ)..1, g τ := by
    dsimp [G]
    exact intervalIntegral.integral_const_mul ‖d‖ g
  rw [hG_eval] at h_int_le
  exact h_int_le

end Hilbert16.AdditiveB
