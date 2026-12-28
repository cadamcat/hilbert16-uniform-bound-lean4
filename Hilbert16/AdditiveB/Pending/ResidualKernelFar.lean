import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.AdditiveB.Pending.ResidualFarSegment
import Hilbert16.AdditiveB.Pending.ResidualIntegratingFactor
import Hilbert16.AdditiveB.Pending.ResidualLegIntegral
import Hilbert16.AdditiveB.Pending.ResidualLogSegment
import Hilbert16.AdditiveB.Pending.ResidualPolygonChain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
/-! # The zero-data inverse at points of the opposite vertex ball outside the polygon -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set MeasureTheory
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditiveA

/- Proof sketch. Take `θ₀ := 8192 * (1 + K) + 2`, `C₀ := 64`, `λ := if 0 < Δ then lamR else lamL`
(the rate at the far vertex), and
`J Δ κ lamL lamR := exp (λ / 8) * (if |κ| ≤ K |Δ| then 64 / |Δ| else 64 * (1 + |Δ| + 1/|Δ|) *
exp (|Δ| + |κ|) * exp ((|κ| + 2) * log (1 + 32768 (|κ| + 1) (1 + 1/|Δ|)))`.
For a target `w` in the far ball outside the polygon, `ε := if 0 < Δ then -1 else 1`, the point
`p := -ε (9R - 1/32)` and the segment `p → w` of `residual_far_segment` (inside the far ball,
`‖w - p‖ ≤ -16 ε re (w - p)`), and the chain from the start vertex to `p` through the
imaginary-axis point `B := ±(9R - 1/32)/16 I` (each leg in the extended polygon on the closed
parameter interval, moving away from the start vertex with slope at most `4`).
Split `Φ ζ - Φ w = Δ (ζ - w) + (Δ γ + κ) (L ζ - L w)`; with `u := ε re (ζ - p) ≥ s / 4`
(`s` the remaining chain length), `d := -ε re (w - p) ≥ ℓ / 16`, `Δ ε = -|Δ|` and moduli
`> q / 256` on the polygon legs, `≥ 35 q` on the far segment, one gets
`re (Φ ζ - Φ w) ≤ -(|Δ|/8) s + (|Δ|/32) s + c₁` with `c₁ = -|Δ| ℓ/32` in the ratio case
(`|κ| ≤ K |Δ|`, `θ₁ ≥ 8192 (1+K)`) and `c₁ = |Δ| + |κ| + |κ| log c'` otherwise, where
`c' := 1 + 32768 (|κ|+1) (1+1/|Δ|)` absorbs `(1 + 256 s) ^ |κ| ≤ c' ^ |κ| exp (|Δ| s / 32)`.
The weight is `1` on the polygon legs and at most `exp (λ/16)` on the far segment, while the
weight at `w` is `exp (λ ‖w - v'‖) ≥ 1`; so `‖f ζ‖ ≤ M exp (λ/8) weight w =: M'` throughout.
By `residual_leg_integral` (assembled in `far_leg_bound`) the two polygon legs of
`H w - H v` (with `H := exp Φ · t`, `H v = 0`) are at most `M' (16/|Δ|) exp c₁` each and
the far segment, which only runs at slope sixteen, at most `M' (32/|Δ|) exp c₁far`, so
`‖t w‖ ≤ M' (64/|Δ|) exp c₁ ≤ J M weight w` in both cases. -/

section Helpers

/-- The complex norm bound from the squared real and imaginary parts. -/
private lemma far_norm_of_parts (z : ℂ) (c : ℝ) (h : z.re * z.re + z.im * z.im ≤ c * c)
    (hc : 0 ≤ c) : ‖z‖ ≤ c := by
  have hns : Complex.normSq z ≤ c * c := by rw [Complex.normSq_apply]; exact h
  rw [Complex.normSq_eq_norm_sq] at hns
  have h1 : ‖z‖ ^ 2 ≤ c ^ 2 := by nlinarith [hns]
  have key : (‖z‖ - c) * (‖z‖ + c) ≤ 0 := by nlinarith [h1]
  have hp : 0 ≤ ‖z‖ + c := by linarith [norm_nonneg z]
  nlinarith [key, hp]

/-- The real part of a product is at most the product of the norms. -/
private lemma far_re_le_norm_mul (x y : ℂ) : (x * y).re ≤ ‖x‖ * ‖y‖ := by
  have h1 : (x * y).re ≤ |(x * y).re| := le_abs_self _
  have h2 : |(x * y).re| ≤ ‖x * y‖ := Complex.abs_re_le_norm (x * y)
  have h3 : ‖x * y‖ = ‖x‖ * ‖y‖ := norm_mul x y
  linarith [h1, h2, h3, norm_nonneg x, norm_nonneg y]

/-- The logarithm of a ratio of two positive numbers, bounded by the relative gap. -/
private lemma far_log_abs_le (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    |Real.log x - Real.log y| ≤ Real.log (1 + |x - y| / min x y) := by
  rcases le_total x y with hxy | hxy
  · have hmin : min x y = x := min_eq_left hxy
    have hxyneg : x - y ≤ 0 := by linarith
    have habs : |x - y| = y - x := by rw [abs_of_nonpos hxyneg]; ring
    have hd : y / x = 1 + |x - y| / x := by
      rw [habs]
      field_simp
      linarith
    have h1 : Real.log y - Real.log x = Real.log (y / x) :=
      (Real.log_div hy.ne' hx.ne').symm
    have h2 : Real.log (y / x) ≤ Real.log (1 + |x - y| / min x y) := by
      refine Real.log_le_log (by positivity) ?_
      rw [hmin, hd]
    have hle : Real.log x - Real.log y ≤ 0 := by
      have := Real.log_le_log hx hxy
      linarith
    rw [abs_of_nonpos hle]
    linarith
  · have hmin : min x y = y := min_eq_right hxy
    have hxynonneg : 0 ≤ x - y := by linarith
    have habs : |x - y| = x - y := abs_of_nonneg hxynonneg
    have hd : x / y = 1 + |x - y| / y := by
      rw [habs]
      field_simp
      linarith
    have h1 : Real.log x - Real.log y = Real.log (x / y) :=
      (Real.log_div hx.ne' hy.ne').symm
    have h2 : Real.log (x / y) ≤ Real.log (1 + |x - y| / min x y) := by
      refine Real.log_le_log (by positivity) ?_
      rw [hmin, hd]
    have hle : 0 ≤ Real.log x - Real.log y := by
      have := Real.log_le_log hy hxy
      linarith
    rw [abs_of_nonneg hle]
    linarith

/-- The scaled elementary inequality `log (1 + x) ≤ log a + x / a` for `a ≥ 1`. -/
private lemma far_log_le_scaled (a x : ℝ) (ha : 1 ≤ a) (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ Real.log a + x / a := by
  have ha0 : 0 < a := by linarith
  have h1 : 1 + x ≤ a * (1 + x / a) := by
    have hring : a * (1 + x / a) = a + x := by field_simp
    linarith
  have h2 : a * (1 + x / a) ≤ a * Real.exp (x / a) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have := Real.add_one_le_exp (x / a)
    linarith
  have h3 : 1 + x ≤ a * Real.exp (x / a) := h1.trans h2
  have h4 : Real.log (1 + x) ≤ Real.log (a * Real.exp (x / a)) :=
    Real.log_le_log (by linarith) h3
  rw [Real.log_mul ha0.ne' (Real.exp_pos _).ne', Real.log_exp] at h4
  linarith

/-- The total exponential decay over the unit interval. -/
private lemma far_decay_integral (c : ℝ) :
    c * ∫ τ in (0 : ℝ)..1, Real.exp (c * (τ - 1)) ≤ 1 := by
  have hd : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ => Real.exp (c * (τ - 1))) (c * Real.exp (c * (τ - 1))) τ := by
    intro τ _
    have hsub : HasDerivAt (fun τ => τ - 1) 1 τ :=
      (hasDerivAt_sub_const_iff 1).mpr (hasDerivAt_id' τ)
    have h1 : HasDerivAt (fun τ => c * (τ - 1)) c τ := by
      simpa using HasDerivAt.const_mul c hsub
    have hexp := HasDerivAt.exp h1
    rw [mul_comm] at hexp
    exact hexp
  have hint : IntervalIntegrable (fun τ => c * Real.exp (c * (τ - 1))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    apply Continuous.continuousOn
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have hsplit : c * ∫ τ in (0 : ℝ)..1, Real.exp (c * (τ - 1))
      = ∫ τ in (0 : ℝ)..1, c * Real.exp (c * (τ - 1)) :=
    (intervalIntegral.integral_const_mul c _).symm
  rw [hsplit, hFTC]
  have h0 : (0 : ℝ) ≤ Real.exp (c * (0 - 1)) := (Real.exp_pos _).le
  have heq : Real.exp (c * (1 - 1)) = 1 := by norm_num
  rw [heq]
  linarith

/-- The fundamental estimate along one piece of the path to the far target: if the kernel
exponent decays along the piece at rate `c₀` in the remaining length, up to a linear error
`c₂ ≤ c₀/2` and a constant `c₁`, then the primitive increments by at most
`M' (2/c₀) exp c₁`. -/
private lemma far_leg_bound {Φ f H : ℂ → ℂ} {Ω : Set ℂ} {z : ℂ}
    (hH : ∀ w ∈ Ω, HasDerivAt H (Complex.exp (Φ w) * f w) w)
    (hcont : ContinuousOn (fun w => Complex.exp (Φ w) * f w) Ω)
    {a b : ℂ} (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, a + (τ : ℂ) * (b - a) ∈ Ω)
    (S c₀ c₁ c₂ M' : ℝ) (hS : 0 ≤ S) (hM' : 0 ≤ M')
    (hpt : ∀ τ ∈ Icc (0 : ℝ) 1,
      (Φ (a + (τ : ℂ) * (b - a)) - z).re ≤
        -c₀ * ((1 - τ) * ‖b - a‖ + S) + c₁ + c₂ * ((1 - τ) * ‖b - a‖ + S))
    (hwt : ∀ τ ∈ Icc (0 : ℝ) 1, ‖f (a + (τ : ℂ) * (b - a))‖ ≤ M')
    (hc₀ : 0 < c₀) (_hc₂ : 0 ≤ c₂) (hc₂c₀ : c₂ ≤ c₀ / 2) :
    ‖Complex.exp (-z) * (H b - H a)‖ ≤ M' * (2 / c₀) * Real.exp c₁ := by
  have hℓ0 : 0 ≤ ‖b - a‖ := norm_nonneg _
  have hα0 : 0 < c₀ - c₂ := by linarith
  have hαS : (0 : ℝ) ≤ (c₀ - c₂) * S := mul_nonneg hα0.le hS
  have hexpS : Real.exp (-(c₀ - c₂) * S) ≤ 1 := by
    have h1 : (0 : ℝ) ≤ (c₀ - c₂) * S := mul_nonneg hα0.le hS
    have h2 : -(c₀ - c₂) * S = -((c₀ - c₂) * S) := by ring
    have h3 : -(c₀ - c₂) * S ≤ 0 := by linarith
    have h4 := Real.exp_le_exp.mpr h3
    rwa [Real.exp_zero] at h4
  set g : ℝ → ℝ := fun τ =>
    (M' * Real.exp c₁ * Real.exp (-(c₀ - c₂) * S)) *
      Real.exp ((c₀ - c₂) * ‖b - a‖ * (τ - 1)) with hg
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    apply Continuous.continuousOn
    dsimp only [g]
    fun_prop
  have hpt' : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖Complex.exp (Φ (a + (τ : ℂ) * (b - a)) - z)‖ *
        ‖f (a + (τ : ℂ) * (b - a))‖ ≤ g τ := by
    intro τ hτ
    have hre := hpt τ hτ
    have hexp : ‖Complex.exp (Φ (a + (τ : ℂ) * (b - a)) - z)‖ ≤
        Real.exp (-(c₀ - c₂) * ((1 - τ) * ‖b - a‖ + S)) * Real.exp c₁ := by
      rw [Complex.norm_exp, ← Real.exp_add]
      have hsplt : -c₀ * ((1 - τ) * ‖b - a‖ + S) + c₁ + c₂ * ((1 - τ) * ‖b - a‖ + S)
          = -(c₀ - c₂) * ((1 - τ) * ‖b - a‖ + S) + c₁ := by ring
      rw [hsplt] at hre
      exact Real.exp_le_exp.mpr hre
    have hw := hwt τ hτ
    have hga : 0 ≤ Real.exp (-(c₀ - c₂) * ((1 - τ) * ‖b - a‖ + S)) * Real.exp c₁ :=
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hfun : Real.exp (-(c₀ - c₂) * ((1 - τ) * ‖b - a‖ + S)) * Real.exp c₁
        = Real.exp c₁ * (Real.exp (-(c₀ - c₂) * S) *
          Real.exp ((c₀ - c₂) * ‖b - a‖ * (τ - 1))) := by
      have harg : -(c₀ - c₂) * ((1 - τ) * ‖b - a‖ + S)
          = -(c₀ - c₂) * S + (c₀ - c₂) * ‖b - a‖ * (τ - 1) := by ring
      rw [harg, Real.exp_add]
      ring
    dsimp only [g]
    calc ‖Complex.exp (Φ (a + (τ : ℂ) * (b - a)) - z)‖ *
        ‖f (a + (τ : ℂ) * (b - a))‖
        ≤ (Real.exp (-(c₀ - c₂) * ((1 - τ) * ‖b - a‖ + S)) * Real.exp c₁) * M' :=
          mul_le_mul hexp hw (norm_nonneg _) hga
    _ = Real.exp c₁ * (Real.exp (-(c₀ - c₂) * S) *
          Real.exp ((c₀ - c₂) * ‖b - a‖ * (τ - 1))) * M' := by rw [hfun]
    _ = (M' * Real.exp c₁ * Real.exp (-(c₀ - c₂) * S)) *
        Real.exp ((c₀ - c₂) * ‖b - a‖ * (τ - 1)) := by ring
  have hmain := residual_leg_integral (Ω := Ω) (Φ := Φ) (f := f) (H := H) hH hcont hseg z
    hg_cont hpt'
  by_cases hℓz : ‖b - a‖ = 0
  · have hba : b = a := by
      have h0 := norm_eq_zero.mp hℓz
      exact sub_eq_zero.mp h0
    rw [hba, sub_self, mul_zero, norm_zero]
    have hc2 : (0 : ℝ) < 2 / c₀ := div_pos two_pos hc₀
    have hprod1 : (0 : ℝ) ≤ M' * (2 / c₀) := mul_nonneg hM' hc2.le
    have := Real.exp_pos c₁
    nlinarith [hprod1]
  · have hℓpos : 0 < ‖b - a‖ := lt_of_le_of_ne hℓ0 (Ne.symm hℓz)
    have hg_eval : (∫ τ in (0 : ℝ)..1, g τ) =
        (M' * Real.exp c₁ * Real.exp (-(c₀ - c₂) * S)) *
          ∫ τ in (0 : ℝ)..1, Real.exp ((c₀ - c₂) * ‖b - a‖ * (τ - 1)) := by
      rw [hg]
      exact intervalIntegral.integral_const_mul _ _
    rw [hg_eval] at hmain
    have hdecay := far_decay_integral ((c₀ - c₂) * ‖b - a‖)
    have hintpos : (0 : ℝ) < (c₀ - c₂) * ‖b - a‖ := mul_pos hα0 hℓpos
    have hintb : ∫ τ in (0 : ℝ)..1, Real.exp ((c₀ - c₂) * ‖b - a‖ * (τ - 1)) ≤
        ((c₀ - c₂) * ‖b - a‖)⁻¹ := by
      have hinv : ((c₀ - c₂) * ‖b - a‖)⁻¹ = 1 / ((c₀ - c₂) * ‖b - a‖) :=
        (one_div _).symm
      rw [hinv, le_div_iff₀ hintpos]
      nlinarith [hdecay]
    have hconst : (0 : ℝ) ≤ M' * Real.exp c₁ * Real.exp (-(c₀ - c₂) * S) := by
      have h1 : (0 : ℝ) ≤ M' * Real.exp c₁ := mul_nonneg hM' (Real.exp_pos _).le
      have := Real.exp_pos (-(c₀ - c₂) * S)
      nlinarith
    have hℓI : ‖b - a‖ * ∫ τ in (0 : ℝ)..1, Real.exp ((c₀ - c₂) * ‖b - a‖ * (τ - 1)) ≤
        ‖b - a‖ * ((c₀ - c₂) * ‖b - a‖)⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_left hintb hℓ0
      have h2 : ‖b - a‖ * (1 / ((c₀ - c₂) * ‖b - a‖))
          = ‖b - a‖ * ((c₀ - c₂) * ‖b - a‖)⁻¹ := by rw [one_div]
      linarith
    have hstep : ‖b - a‖ * ((M' * Real.exp c₁ * Real.exp (-(c₀ - c₂) * S)) *
        ∫ τ in (0 : ℝ)..1, Real.exp ((c₀ - c₂) * ‖b - a‖ * (τ - 1))) ≤
        M' * Real.exp c₁ * Real.exp (-(c₀ - c₂) * S) *
        ((c₀ - c₂) * ‖b - a‖)⁻¹ * ‖b - a‖ := by
      have h1 := mul_le_mul_of_nonneg_left hℓI hconst
      calc ‖b - a‖ * ((M' * Real.exp c₁ * Real.exp (-(c₀ - c₂) * S)) *
          ∫ τ in (0 : ℝ)..1, Real.exp ((c₀ - c₂) * ‖b - a‖ * (τ - 1)))
      _ = (M' * Real.exp c₁ * Real.exp (-(c₀ - c₂) * S)) *
          (‖b - a‖ *
            ∫ τ in (0 : ℝ)..1, Real.exp ((c₀ - c₂) * ‖b - a‖ * (τ - 1))) := by ring
      _ ≤ (M' * Real.exp c₁ * Real.exp (-(c₀ - c₂) * S)) *
          (‖b - a‖ * ((c₀ - c₂) * ‖b - a‖)⁻¹) := h1
      _ = M' * Real.exp c₁ * Real.exp (-(c₀ - c₂) * S) *
          ((c₀ - c₂) * ‖b - a‖)⁻¹ * ‖b - a‖ := by ring
    rw [← one_div] at hstep
    have hD : (1 : ℝ) / (c₀ - c₂) * (c₀ - c₂) = 1 :=
      div_mul_cancel₀ 1 (ne_of_gt hα0)
    have hDnn : (0 : ℝ) ≤ 1 / (c₀ - c₂) :=
      div_nonneg zero_le_one (le_of_lt hα0)
    have hc2c0 : (0 : ℝ) ≤ c₀ - 2 * c₂ := by linarith
    have hinv : (1 : ℝ) / (c₀ - c₂) ≤ 2 / c₀ := by
      rw [le_div_iff₀ hc₀]
      nlinarith [hD, hDnn, hc2c0]
    have hpos' : (0 : ℝ) ≤ M' * Real.exp c₁ := mul_nonneg hM' (Real.exp_pos _).le
    have hYnn : (0 : ℝ) ≤ M' * Real.exp c₁ * (1 / (c₀ - c₂)) := by
      nlinarith [hDnn, hpos']
    calc ‖Complex.exp (-z) * (H b - H a)‖
        ≤ ‖b - a‖ * ((M' * Real.exp c₁ * Real.exp (-(c₀ - c₂) * S)) *
          ∫ τ in (0 : ℝ)..1, Real.exp ((c₀ - c₂) * ‖b - a‖ * (τ - 1))) := hmain
      _ ≤ M' * Real.exp c₁ * Real.exp (-(c₀ - c₂) * S) *
          (1 / ((c₀ - c₂) * ‖b - a‖)) * ‖b - a‖ := hstep
      _ = M' * Real.exp c₁ * (1 / (c₀ - c₂)) * Real.exp (-(c₀ - c₂) * S) := by
          field_simp [hℓz, ne_of_gt hα0]
      _ ≤ M' * Real.exp c₁ * (1 / (c₀ - c₂)) * 1 :=
          mul_le_mul_of_nonneg_left hexpS hYnn
      _ = M' * Real.exp c₁ * (1 / (c₀ - c₂)) := by ring
      _ ≤ M' * Real.exp c₁ * (2 / c₀) :=
          mul_le_mul_of_nonneg_left hinv hpos'
      _ = M' * (2 / c₀) * Real.exp c₁ := by ring

/-- The logarithmic difference of two moduli above `r`, in terms of the absolute gap. -/
private lemma far_log_modulus {x y r t : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
    (hmin : r ≤ min x y) (hxy : |x - y| ≤ t) :
    |Real.log x - Real.log y| ≤ Real.log (1 + t / r) := by
  have h0 := far_log_abs_le x y hx hy
  have hminpos : 0 < min x y := lt_of_lt_of_le hr hmin
  have htnn : (0 : ℝ) ≤ t := (abs_nonneg _).trans hxy
  have hstep1 : |x - y| * min x y ≤ t * min x y :=
    mul_le_mul_of_nonneg_right hxy (le_of_lt hminpos)
  have hstep2 : |x - y| * r ≤ |x - y| * min x y :=
    mul_le_mul_of_nonneg_left hmin (abs_nonneg _)
  have h1 : |x - y| / min x y ≤ t / r := by
    rw [div_le_div_iff₀ hminpos hr]
    linarith [hstep1, hstep2]
  exact h0.trans (Real.log_le_log (by positivity) (by linarith))

end Helpers

section Geometry

/-- Every point of a standard extended polygon has modulus above `q / 256`. -/
private lemma far_domain_norm (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) (w : ℂ)
    (hw : w ∈ G.domain upper q R) : q / 256 < ‖w‖ := by
  rcases hG with ⟨hfactor, _, htilt, hobstacle, hvertex, _⟩
  have hq1 : 1 < q := G.threshold_large.trans hq
  have hqpos : 0 < q := by linarith
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon at hw
  rcases hw with hw | hright
  · rcases hw with hpoly | hleft
    · simp only [additivePolygon, Set.mem_ofPred_eq] at hpoly
      rcases hpoly with ⟨_, _, _, him⟩
      rw [htilt, hobstacle] at him
      have himNorm : q / 128 - |w.re| / 16 < (if upper then w.im else -w.im) := by
        convert him using 1 <;> ring
      by_cases hRe : q / 128 ≤ |w.re|
      · calc
          q / 256 < q / 128 := by linarith
          _ ≤ |w.re| := hRe
          _ ≤ ‖w‖ := Complex.abs_re_le_norm w
      · have hRe' : |w.re| < q / 128 := lt_of_not_ge hRe
        have him' : q / 128 - |w.re| / 16 < |w.im| := by
          cases upper with
          | false =>
              have hle : -w.im ≤ |w.im| := by
                calc
                  -w.im ≤ |-w.im| := le_abs_self _
                  _ = |w.im| := abs_neg _
              exact lt_of_lt_of_le himNorm hle
          | true =>
              exact lt_of_lt_of_le himNorm (le_abs_self _)
        have himLower : q / 128 - q / 2048 < |w.im| := by
          calc
            q / 128 - q / 2048 < q / 128 - |w.re| / 16 := by nlinarith
            _ < |w.im| := him'
        have hconstant : q / 256 < q / 128 - q / 2048 := by nlinarith
        exact hconstant.trans (lt_of_lt_of_le himLower (Complex.abs_im_le_norm w))
    · rw [hfactor, hvertex] at hleft
      have hball : dist w (-((9 * R : ℝ) : ℂ)) < 1 / 16 :=
        Metric.mem_ball.mp hleft
      have hdist : ‖(-((9 * R : ℝ) : ℂ)) - w‖ < 1 / 16 := by
        have hsymm : dist (-((9 * R : ℝ) : ℂ)) w < 1 / 16 := by
          simpa [dist_comm] using hball
        simpa [dist_eq_norm] using hsymm
      have hcenter : ‖-((9 * R : ℝ) : ℂ)‖ = 9 * R := by
        have hRpos : 0 < R := (mul_pos (by norm_num : (0 : ℝ) < 4) hqpos).trans hR
        simp [abs_of_nonneg hRpos.le]
      have hnear : 9 * R - 1 / 16 < ‖w‖ := by
        have htriangle := norm_sub_norm_le (-((9 * R : ℝ) : ℂ)) w
        rw [hcenter] at htriangle
        linarith
      have hlarge : q / 256 < 9 * R - 1 / 16 := by nlinarith
      exact hlarge.trans hnear
  · rw [hfactor, hvertex] at hright
    have hball : dist w ((9 * R : ℝ) : ℂ) < 1 / 16 :=
      Metric.mem_ball.mp hright
    have hdist : ‖((9 * R : ℝ) : ℂ) - w‖ < 1 / 16 := by
      have hsymm : dist ((9 * R : ℝ) : ℂ) w < 1 / 16 := by
        simpa [dist_comm] using hball
      simpa [dist_eq_norm] using hsymm
    have hcenter : ‖((9 * R : ℝ) : ℂ)‖ = 9 * R := by
      have hRpos : 0 < R := (mul_pos (by norm_num : (0 : ℝ) < 4) hqpos).trans hR
      simp [abs_of_nonneg hRpos.le]
    have hnear : 9 * R - 1 / 16 < ‖w‖ := by
      have htriangle := norm_sub_norm_le ((9 * R : ℝ) : ℂ) w
      rw [hcenter] at htriangle
      linarith
    have hlarge : q / 256 < 9 * R - 1 / 16 := by nlinarith
    exact hlarge.trans hnear

/-- Points of a vertex ball of a standard geometry stay in its domain. -/
private lemma far_ball_domain (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R ε : ℝ) (hε : ε = -1 ∨ ε = 1) :
    Metric.ball (((ε * (G.factor * R) : ℝ) : ℂ)) G.vertexRadius ⊆ G.domain upper q R := by
  intro z hz
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
  rcases hε with rfl | rfl
  · have hcenter : (((-1 * (G.factor * R) : ℝ) : ℂ)) = (-(G.factor * R : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcenter] at hz
    exact Or.inl (Or.inr hz)
  · have hcenter : (((1 * (G.factor * R) : ℝ) : ℂ)) = ((G.factor * R : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcenter] at hz
    exact Or.inr hz

/-- Points of the opposite vertex ball of a standard geometry stay above modulus `35 q`. -/
private lemma far_ball_norm (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R ε : ℝ) (hq : (1 : ℝ) < q) (hR : 4 * q < R) (hε : ε = -1 ∨ ε = 1)
    (z : ℂ) (hz : z ∈ Metric.ball (-(((ε * (G.factor * R)) : ℝ) : ℂ)) G.vertexRadius) :
    35 * q ≤ ‖z‖ := by
  have hqpos : 0 < q := by linarith
  have hRpos : 0 < R := by linarith
  have hf9 : G.factor = 9 := hG.1
  have hvr : G.vertexRadius = 1 / 16 := hG.2.2.2.2.1
  have hc : ‖-(((ε * (G.factor * R)) : ℝ) : ℂ)‖ = 9 * R := by
    have hR9 : (0 : ℝ) < 9 * R := by nlinarith
    have hinner : ∀ y : ℝ, ‖(((y : ℝ) : ℂ))‖ = |y| := by
      intro y
      simp [Complex.norm_real]
    rcases hε with rfl | rfl
    · have hval : -((((-1 * (G.factor * R)) : ℝ) : ℂ) : ℂ) = (((9 * R) : ℝ) : ℂ) := by
        rw [hf9]; push_cast; ring
      rw [hval, hinner, abs_of_pos hR9]
    · have hval : -((((1 * (G.factor * R)) : ℝ) : ℂ) : ℂ) = (((-(9 * R)) : ℝ) : ℂ) := by
        rw [hf9]; push_cast; ring
      rw [hval, hinner, abs_neg, abs_of_pos hR9]
  have hdist : ‖-(((ε * (G.factor * R)) : ℝ) : ℂ) - z‖ < 1 / 16 := by
    have h1 : dist z (-(((ε * (G.factor * R)) : ℝ) : ℂ)) < 1 / 16 := by
      rw [hvr] at hz; exact Metric.mem_ball.mp hz
    rw [dist_comm, dist_eq_norm] at h1
    exact h1
  have htriangle := norm_sub_norm_le (-(((ε * (G.factor * R)) : ℝ) : ℂ)) z
  rw [hc] at htriangle
  have hbig : 35 * q ≤ 9 * R - 1 / 16 := by
    nlinarith [hR, hqpos]
  linarith

/-- The point of the imaginary axis over the obstacle line at height proportional to
`x`, used to jump from the decaying vertex to the far side of the polygon. -/
private def farAxisPoint (upper : Bool) (x : ℝ) : ℂ :=
  Complex.I * ((((if upper then (1 : ℝ) else -1) * x / 16) : ℝ) : ℂ)

private lemma farAxisPoint_re (upper : Bool) (x : ℝ) : (farAxisPoint upper x).re = 0 := by
  simp only [farAxisPoint, Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma farAxisPoint_im (upper : Bool) (x : ℝ) :
    (farAxisPoint upper x).im = (if upper then (1 : ℝ) else -1) * x / 16 := by
  simp only [farAxisPoint, Complex.mul_im, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul]
  cases upper <;> simp <;> ring

/-! The signed imaginary part as a product by the side sign. -/
private lemma far_ite_mul (upper : Bool) (A : ℝ) :
    (if upper then A else -A) = (if upper then (1 : ℝ) else -1) * A := by
  cases upper <;> simp

set_option maxHeartbeats 1600000 in
/-- The two-segment chain from the decaying vertex of a standard geometry to the real
polygon point at distance `1/32` from the opposite vertex, through an imaginary-axis
point: both closed legs lie in the extended polygon, move away from the decaying vertex
with slope at most `4`, and end no further than the target. -/
private lemma far_chain (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R ε : ℝ) (hq : (1 : ℝ) < q) (hR : 4 * q < R)
    (hε : ε = -1 ∨ ε = 1) :
    ∃ B p : ℂ, p = (((-ε * (G.factor * R - 1 / 32)) : ℝ) : ℂ) ∧ B.re = 0 ∧
    0 ≤ (if upper then (1 : ℝ) else -1) * B.im ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, ((((ε * (G.factor * R)) : ℝ) : ℂ) +
        (τ : ℂ) * (B - (((ε * (G.factor * R)) : ℝ) : ℂ)) ∈ G.domain upper q R) ∧
      (0 < τ → (((ε * (G.factor * R)) : ℝ) : ℂ) +
        (τ : ℂ) * (B - (((ε * (G.factor * R)) : ℝ) : ℂ)) ∈
        additivePolygon G.factor G.slope G.obstacle G.tilt q R upper)) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, B + (τ : ℂ) * (p - B) ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) ∧
    ε * (B - (((ε * (G.factor * R)) : ℝ) : ℂ)).re ≤ 0 ∧
    ‖B - (((ε * (G.factor * R)) : ℝ) : ℂ)‖ ≤ 4 * |(B - (((ε * (G.factor * R)) : ℝ) : ℂ)).re| ∧
    ε * (p - B).re ≤ 0 ∧ ‖p - B‖ ≤ 4 * |(p - B).re| := by
  have hqpos : 0 < q := by linarith
  have hRpos : 0 < R := by linarith
  have hf9 : G.factor = 9 := hG.1
  have hs3 : G.slope = 3 := hG.2.1
  have ht16 : G.tilt = 1 / 16 := hG.2.2.1
  have ho128 : G.obstacle = 1 / 128 := hG.2.2.2.1
  have hR9 : (0 : ℝ) < 9 * R := by nlinarith
  have hXpos : (0 : ℝ) < 9 * R - 1 / 32 := by nlinarith
  have hXnn : (0 : ℝ) ≤ (9 * R - 1 / 32) / 16 := by nlinarith
  have hqR : q < 72 * R - 1 / 4 := by
    have h72 : 288 * q < 72 * R := by
      calc 288 * q = 72 * (4 * q) := by ring
        _ < 72 * R := mul_lt_mul_of_pos_left hR (by norm_num)
    nlinarith [h72, hq]
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hs2 : (if upper then (1 : ℝ) else -1) * (if upper then (1 : ℝ) else -1) = 1 := by
    cases upper <;> simp
  have hsignabs : |(if upper then (1 : ℝ) else -1)| = 1 := by
    cases upper <;> simp
  set v : ℂ := (((ε * (G.factor * R)) : ℝ) : ℂ) with hvdef
  set p : ℂ := (((-ε * (G.factor * R - 1 / 32)) : ℝ) : ℂ) with hpdef
  set B : ℂ := farAxisPoint upper (G.factor * R - 1 / 32) with hBdef
  have hBre : B.re = 0 := farAxisPoint_re upper (G.factor * R - 1 / 32)
  have hBim : B.im = (if upper then (1 : ℝ) else -1) * (G.factor * R - 1 / 32) / 16 :=
    farAxisPoint_im upper (G.factor * R - 1 / 32)
  have hvre : v.re = ε * (G.factor * R) := Complex.ofReal_re _
  have hvim : v.im = 0 := Complex.ofReal_im _
  have hpre : p.re = -ε * (G.factor * R - 1 / 32) := Complex.ofReal_re _
  have hpim : p.im = 0 := Complex.ofReal_im _
  refine ⟨B, p, rfl, hBre, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the axis point is on the correct side of the real axis
    rw [hBim, hf9]
    nlinarith [hXpos, hs2]
  · -- the first leg lies in the extended polygon on the closed parameter interval
    intro τ hτ
    by_cases hτ0 : τ = 0
    · refine ⟨?_, fun hpos => absurd hpos (by rw [hτ0]; norm_num)⟩
      rw [hτ0, Complex.ofReal_zero, zero_mul, add_zero]
      refine far_ball_domain G hG upper q R ε hε ?_
      rw [Metric.mem_ball, dist_self]
      exact G.vertexRadius_positive
    · have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
      have hτle : τ ≤ 1 := hτ.2
      have hγre : (v + (τ : ℂ) * (B - v)).re = (1 - τ) * (ε * (9 * R)) := by
        simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
          Complex.ofReal_im, hBre, hvre, hvim]
        rw [hf9]
        ring
      have hγim : (v + (τ : ℂ) * (B - v)).im =
          τ * ((9 * R - 1 / 32) / 16) * (if upper then (1 : ℝ) else -1) := by
        simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.ofReal_re,
          Complex.ofReal_im, hBim, hvim]
        rw [hf9]
        ring
      have habsre : |(v + (τ : ℂ) * (B - v)).re| = (1 - τ) * (9 * R) := by
        rw [hγre, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ)]
        rcases hε with rfl | rfl
        · rw [neg_one_mul, abs_neg, abs_of_pos hR9]
        · rw [one_mul, abs_of_pos hR9]
      have habsim : |(v + (τ : ℂ) * (B - v)).im| = τ * ((9 * R - 1 / 32) / 16) := by
        rw [hγim, abs_mul, abs_mul, hsignabs, mul_one, abs_of_pos hτpos,
          abs_of_nonneg hXnn]
      have hifim : (if upper then (v + (τ : ℂ) * (B - v)).im else
          -(v + (τ : ℂ) * (B - v)).im) = τ * ((9 * R - 1 / 32) / 16) := by
        rw [far_ite_mul upper ((v + (τ : ℂ) * (B - v)).im), hγim]
        linear_combination (τ * ((9 * R - 1 / 32) / 16)) * hs2
      have habslt : (1 - τ) * (9 * R) < 9 * R := by nlinarith [hτpos, hR9]
      have hstrip := abs_lt.mp (by rw [habsre]; exact habslt)
      have hpoly : (v + (τ : ℂ) * (B - v)) ∈
          additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
        simp only [additivePolygon, Set.mem_ofPred_eq]
        rw [habsre, hifim, habsim, hf9, hs3, ht16, ho128]
        refine ⟨by linarith [hstrip.1], by linarith [hstrip.2], ?_, ?_⟩
        · have hRHS : 3 * (9 * R - (1 - τ) * (9 * R)) = τ * (27 * R) := by ring
          rw [hRHS]
          refine mul_lt_mul_of_pos_left ?_ hτpos
          linarith [hR9]
        · have hkey : q < 72 * R - τ / 4 := by nlinarith [hqR, hτle]
          linarith
      refine ⟨?_, fun _ => hpoly⟩
      unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
      exact Or.inl (Or.inl hpoly)
  · -- the second leg lies in the polygon on the closed parameter interval
    intro τ hτ
    have hτpos : 0 ≤ τ := hτ.1
    have hτle : τ ≤ 1 := hτ.2
    have hγre : (B + (τ : ℂ) * (p - B)).re = -τ * (ε * (9 * R - 1 / 32)) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, hBre, hpre]
      rw [hf9]
      ring
    have hγim : (B + (τ : ℂ) * (p - B)).im =
        (1 - τ) * ((9 * R - 1 / 32) / 16) * (if upper then (1 : ℝ) else -1) := by
      simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, hBim, hpim]
      rw [hf9]
      ring
    have habsre : |(B + (τ : ℂ) * (p - B)).re| = τ * (9 * R - 1 / 32) := by
      rw [hγre, abs_mul, abs_neg, abs_of_nonneg hτpos, abs_mul]
      rcases hε with rfl | rfl
      · rw [abs_neg, abs_one, one_mul, abs_of_pos hXpos]
      · rw [abs_one, one_mul, abs_of_pos hXpos]
    have habsim : |(B + (τ : ℂ) * (p - B)).im| = (1 - τ) * ((9 * R - 1 / 32) / 16) := by
      rw [hγim, abs_mul, abs_mul, hsignabs, mul_one,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ), abs_of_nonneg hXnn]
    have hifim : (if upper then (B + (τ : ℂ) * (p - B)).im else
          -(B + (τ : ℂ) * (p - B)).im) = (1 - τ) * ((9 * R - 1 / 32) / 16) := by
      rw [far_ite_mul upper ((B + (τ : ℂ) * (p - B)).im), hγim]
      linear_combination ((1 - τ) * ((9 * R - 1 / 32) / 16)) * hs2
    have habslt : τ * (9 * R - 1 / 32) < 9 * R := by nlinarith [hXpos, hR9]
    have hstrip := abs_lt.mp (by rw [habsre]; exact habslt)
    simp only [additivePolygon, Set.mem_ofPred_eq]
    rw [habsre, hifim, habsim, hf9, hs3, ht16, ho128]
    refine ⟨by linarith [hstrip.1], by linarith [hstrip.2], ?_, ?_⟩
    · have hnn : (0 : ℝ) ≤ 1 - τ := by linarith
      nlinarith [hRpos, hnn, hτpos, mul_nonneg hRpos.le hnn, mul_nonneg hRpos.le hτpos]
    · linarith [hqR]
  · -- the first leg moves away from the decaying vertex
    have hd : (B - v).re = -(ε * (9 * R)) := by
      simp only [Complex.sub_re, hBre, hvre]
      rw [hf9]
      ring
    have hd2 : ε * (B - v).re = -(9 * R) := by
      rw [hd]
      linear_combination (-(9 * R)) * hε2
    rw [hd2]
    linarith [hR9]
  · -- the first leg has slope at most four
    have hd : (B - v).re = -(ε * (9 * R)) := by
      simp only [Complex.sub_re, hBre, hvre]
      rw [hf9]
      ring
    have him : (B - v).im = ((9 * R - 1 / 32) / 16) * (if upper then (1 : ℝ) else -1) := by
      simp only [Complex.sub_im, hBim, hvim]
      rw [hf9]
      ring
    have habsre : |(B - v).re| = 9 * R := by
      rw [hd]
      rcases hε with rfl | rfl
      · rw [neg_one_mul, abs_neg, abs_neg, abs_of_pos hR9]
      · rw [one_mul, abs_neg, abs_of_pos hR9]
    rw [habsre]
    refine far_norm_of_parts _ _ ?_ (by nlinarith : (0 : ℝ) ≤ 4 * (9 * R))
    rw [hd, him]
    have h1 : (-(ε * (9 * R))) * (-(ε * (9 * R))) = (9 * R) * (9 * R) := by
      linear_combination (9 * R) * (9 * R) * hε2
    have h2 : (((9 * R - 1 / 32) / 16) * (if upper then (1 : ℝ) else -1)) *
        (((9 * R - 1 / 32) / 16) * (if upper then (1 : ℝ) else -1)) =
        ((9 * R - 1 / 32) / 16) * ((9 * R - 1 / 32) / 16) := by
      linear_combination (((9 * R - 1 / 32) / 16) * ((9 * R - 1 / 32) / 16)) * hs2
    have hYle : ((9 * R - 1 / 32) / 16) ≤ 9 * R := by linarith [hR9]
    rw [h1, h2]
    nlinarith [hYle, hR9]
  · -- the second leg moves away from the decaying vertex
    have hd : (p - B).re = -ε * (9 * R - 1 / 32) := by
      simp only [Complex.sub_re, hBre, hpre]
      rw [hf9]
      ring
    have hd2 : ε * (p - B).re = -(9 * R - 1 / 32) := by
      rw [hd]
      linear_combination (-(9 * R - 1 / 32)) * hε2
    rw [hd2]
    linarith [hXpos]
  · -- the second leg has slope at most four
    have hd : (p - B).re = -ε * (9 * R - 1 / 32) := by
      simp only [Complex.sub_re, hBre, hpre]
      rw [hf9]
      ring
    have him : (p - B).im = -((9 * R - 1 / 32) / 16) * (if upper then (1 : ℝ) else -1) := by
      simp only [Complex.sub_im, hBim, hpim]
      rw [hf9]
      ring
    have habsε : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
    have habsre : |(p - B).re| = 9 * R - 1 / 32 := by
      rw [hd, abs_mul, abs_neg, habsε, one_mul, abs_of_pos hXpos]
    rw [habsre]
    refine far_norm_of_parts _ _ ?_ (by nlinarith : (0 : ℝ) ≤ 4 * (9 * R - 1 / 32))
    rw [hd, him]
    have h1 : (-ε * (9 * R - 1 / 32)) * (-ε * (9 * R - 1 / 32)) =
        (9 * R - 1 / 32) * (9 * R - 1 / 32) := by
      linear_combination (9 * R - 1 / 32) * (9 * R - 1 / 32) * hε2
    have h2 : (-((9 * R - 1 / 32) / 16) * (if upper then (1 : ℝ) else -1)) *
        (-((9 * R - 1 / 32) / 16) * (if upper then (1 : ℝ) else -1)) =
        ((9 * R - 1 / 32) / 16) * ((9 * R - 1 / 32) / 16) := by
      linear_combination (((9 * R - 1 / 32) / 16) * ((9 * R - 1 / 32) / 16)) * hs2
    have hYle : ((9 * R - 1 / 32) / 16) ≤ 9 * R - 1 / 32 := by linarith [hXpos]
    rw [h1, h2]
    nlinarith [hYle, hXpos]

/-- Points of the opposite vertex ball of a standard geometry stay in its domain. -/
private lemma far_ball_neg_domain (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R ε : ℝ) (hε : ε = -1 ∨ ε = 1) :
    Metric.ball (-(((ε * (G.factor * R)) : ℝ) : ℂ)) G.vertexRadius ⊆ G.domain upper q R := by
  intro z hz
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
  rcases hε with rfl | rfl
  · have hcenter : (-((((-1 * (G.factor * R)) : ℝ) : ℂ))) = ((G.factor * R : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcenter] at hz
    exact Or.inr hz
  · have hcenter : (-((((1 * (G.factor * R)) : ℝ) : ℂ))) = (-(G.factor * R : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcenter] at hz
    exact Or.inl (Or.inr hz)

set_option maxHeartbeats 3000000 in
/-- Pointwise decay of the transport kernel exponent at a polygon point: the drift term
dominates at slope four while the coefficient term costs at most half the gain, the
logarithmic part being absorbed by the constant. Source: `06-additive.tex:333–347`. -/
private lemma far_exp_poly (K : ℝ) (Δ : ℤ) (hΔ : Δ ≠ 0) (κ : ℝ) (γ : ℂ) (L : ℂ → ℂ)
    (w ζ p : ℂ) (S q : ℝ) (hq : (1 : ℝ) < q) (hqbig : 8192 * (1 + K) + 2 ≤ q)
    (hgn : ‖γ‖ ≤ q / 8192) (hmodw : q / 256 < ‖w‖) (hmodζ : q / 256 < ‖ζ‖)
    (hLζw : ‖L ζ - L w‖ ≤ 256 * S / q + ‖w - p‖ / (35 * q))
    (hreζw : (L ζ - L w).re = Real.log ‖ζ‖ - Real.log ‖w‖)
    (hdrift : (Δ : ℝ) * ((ζ - w).re) ≤ -|(Δ : ℝ)| * (S / 4 + ‖w - p‖ / 16))
    (hS : (0 : ℝ) ≤ S) (hzabs : |‖ζ‖ - ‖w‖| ≤ S + ‖w - p‖) :
    (((Δ : ℂ) * (ζ + γ * L ζ) + (κ : ℂ) * L ζ -
        ((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)).re) ≤
      -(|(Δ : ℝ)| / 8) * S + (|(Δ : ℝ)| / 32) * S +
      (if |κ| ≤ K * |(Δ : ℝ)| then -(|(Δ : ℝ)| * ‖w - p‖ / 32)
       else |(Δ : ℝ)| + |κ| +
         |κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) := by

  have hqpos : (0 : ℝ) < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hKq : K < q / 8192 := by linarith
  have hDa : (0 : ℝ) < |(Δ : ℝ)| := by
    have hc : ((Δ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hΔ
    exact abs_pos.mpr hc
  have hD1 : (1 : ℝ) ≤ |(Δ : ℝ)| := by
    have h1 : (1 : ℤ) ≤ Δ ∨ Δ ≤ -1 := by omega
    rcases h1 with h1 | h1
    · have h2 : (1 : ℝ) ≤ ((Δ : ℤ) : ℝ) := by exact_mod_cast h1
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ ((Δ : ℤ) : ℝ))]
      exact h2
    · have h2 : ((Δ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast h1
      rw [abs_of_nonpos (by linarith : ((Δ : ℤ) : ℝ) ≤ 0)]
      linarith
  have hA0 : (0 : ℝ) ≤ |(Δ : ℝ)| := hDa.le
  have hκnn : (0 : ℝ) ≤ |κ| := abs_nonneg _
  have hAS : (0 : ℝ) ≤ |(Δ : ℝ)| * S := mul_nonneg hA0 hS
  have hAℓ : (0 : ℝ) ≤ |(Δ : ℝ)| * ‖w - p‖ := mul_nonneg hA0 (norm_nonneg _)
  have hΦ : (((Δ : ℂ) * (ζ + γ * L ζ) + (κ : ℂ) * L ζ -
      ((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)).re) =
      (Δ : ℝ) * ((ζ - w).re) + (((Δ : ℂ) * γ + (κ : ℂ)) * (L ζ - L w)).re := by
    have hA : (((Δ : ℂ)) * (ζ - w)).re = (Δ : ℝ) * ((ζ - w).re) := by
      push_cast
      simp [Complex.mul_re]
    have hEq : (Δ : ℂ) * (ζ + γ * L ζ) + (κ : ℂ) * L ζ -
        ((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w) =
        (Δ : ℂ) * (ζ - w) + ((Δ : ℂ) * γ + (κ : ℂ)) * (L ζ - L w) := by
      push_cast
      ring
    rw [hEq, Complex.add_re, hA]
  have hcoeff : ∀ X : ℂ, (((Δ : ℂ) * γ + (κ : ℂ)) * X).re ≤
      (|(Δ : ℝ)| * ‖γ‖ + |κ|) * ‖X‖ := by
    intro X
    have hcast : ‖((Δ : ℤ) : ℂ)‖ = |((Δ : ℤ) : ℝ)| := by simp [Complex.norm_real]
    have hnorm : ‖(Δ : ℂ) * γ + (κ : ℂ)‖ ≤ |(Δ : ℝ)| * ‖γ‖ + |κ| := by
      have hcastκ : ‖((κ : ℝ) : ℂ)‖ = |κ| := by simp [Complex.norm_real]
      calc ‖(Δ : ℂ) * γ + (κ : ℂ)‖ ≤ ‖(Δ : ℂ) * γ‖ + ‖(κ : ℂ)‖ := norm_add_le _ _
        _ = |(Δ : ℝ)| * ‖γ‖ + |κ| := by rw [norm_mul, hcast, hcastκ]
    exact (far_re_le_norm_mul _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  rw [hΦ]
  -- the coefficient product splits into the gamma part and the kappa part
  have hsplit : (((Δ : ℂ) * γ + (κ : ℂ)) * (L ζ - L w)).re =
      ((Δ : ℂ) * γ * (L ζ - L w)).re + ((κ : ℂ) * (L ζ - L w)).re := by
    have hEq : ((Δ : ℂ) * γ + (κ : ℂ)) * (L ζ - L w) =
        (Δ : ℂ) * γ * (L ζ - L w) + (κ : ℂ) * (L ζ - L w) := by ring
    rw [hEq, Complex.add_re]
  -- the gamma part grows at the polygon rate
  have hγpart : ((Δ : ℂ) * γ * (L ζ - L w)).re ≤
      |(Δ : ℝ)| * (S / 32 + ‖w - p‖ / 286720) := by
    have hcast : ‖(Δ : ℂ) * γ‖ = |(Δ : ℝ)| * ‖γ‖ := by
      rw [norm_mul]
      simp [Complex.norm_real]
    have hg1 : ‖γ‖ * ‖L ζ - L w‖ ≤
        (q / 8192) * (256 * S / q + ‖w - p‖ / (35 * q)) := by
      have hg1a : ‖γ‖ * ‖L ζ - L w‖ ≤ (q / 8192) * ‖L ζ - L w‖ :=
        mul_le_mul_of_nonneg_right hgn (norm_nonneg _)
      have hg1b : (q / 8192) * ‖L ζ - L w‖ ≤
          (q / 8192) * (256 * S / q + ‖w - p‖ / (35 * q)) :=
        mul_le_mul_of_nonneg_left hLζw (div_nonneg hqpos.le (by norm_num))
      linarith [hg1a, hg1b]
    calc ((Δ : ℂ) * γ * (L ζ - L w)).re
        ≤ ‖(Δ : ℂ) * γ‖ * ‖L ζ - L w‖ := far_re_le_norm_mul _ _
      _ = |(Δ : ℝ)| * ‖γ‖ * ‖L ζ - L w‖ := by rw [hcast]
      _ ≤ |(Δ : ℝ)| * ((q / 8192) * (256 * S / q + ‖w - p‖ / (35 * q))) := by
          have hg2 : |(Δ : ℝ)| * (‖γ‖ * ‖L ζ - L w‖) ≤
              |(Δ : ℝ)| * ((q / 8192) * (256 * S / q + ‖w - p‖ / (35 * q))) :=
            mul_le_mul_of_nonneg_left hg1 hA0
          nlinarith [hg2]
      _ = |(Δ : ℝ)| * (S / 32 + ‖w - p‖ / 286720) := by
          field_simp [hqne]
          ring
  -- the kappa part is absorbed by the constant at the price of a small linear error
  have hκpart : ((κ : ℂ) * (L ζ - L w)).re ≤
      |κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) +
        (|(Δ : ℝ)| / 32) * (S + ‖w - p‖) := by
    have hinvA : (0 : ℝ) < 1 / |(Δ : ℝ)| := one_div_pos.mpr hDa
    have hκ1 : (0 : ℝ) ≤ |κ| + 1 := by linarith
    have h11 : (0 : ℝ) ≤ 1 + 1 / |(Δ : ℝ)| := by linarith
    have hprod1 : (0 : ℝ) ≤ 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|) :=
      mul_nonneg (mul_nonneg (by norm_num) hκ1) h11
    have hc'1 : (1 : ℝ) ≤ 1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|) :=
      le_add_of_nonneg_right hprod1
    have hc'pos : (0 : ℝ) < 1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|) := by
      linarith
    have hAne : |(Δ : ℝ)| ≠ 0 := ne_of_gt hDa
    have hTnn : (0 : ℝ) ≤ S + ‖w - p‖ := add_nonneg hS (norm_nonneg (w - p))
    -- the constant dominates the scaled remainder
    have hAc' : 32768 * (|κ| + 1) ≤
        |(Δ : ℝ)| * (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) := by
      have hEq : |(Δ : ℝ)| * (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) =
          |(Δ : ℝ)| + 32768 * (|κ| + 1) * (|(Δ : ℝ)| + 1) := by
        field_simp [hAne]
      rw [hEq]
      have hmul : |κ| + 1 ≤ (|κ| + 1) * (|(Δ : ℝ)| + 1) := by
        nlinarith [hκ1, hD1]
      nlinarith [hmul, hA0]
    have hbig : 8192 * |κ| ≤
        |(Δ : ℝ)| * q * (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) := by
      have hqX : |(Δ : ℝ)| * (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) ≤
          q * (|(Δ : ℝ)| * (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) := by
        have hXnn : (0 : ℝ) ≤ |(Δ : ℝ)| * (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) :=
          mul_nonneg hA0 (by linarith)
        nlinarith [hXnn, hq]
      nlinarith [hAc', hqX, hκnn]
    have hrem : |κ| * ((256 * (S + ‖w - p‖) / q) /
        (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) ≤
        (|(Δ : ℝ)| / 32) * (S + ‖w - p‖) := by
      have hEq : |κ| * ((256 * (S + ‖w - p‖) / q) /
          (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) =
          |κ| * 256 * (S + ‖w - p‖) /
            (q * (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) := by
        field_simp [hqne, hAne]
      have hqc' : (0 : ℝ) < q * (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) := by
        nlinarith [hqpos, hprod1]
      rw [hEq, div_le_iff₀ hqc']
      have hstep : |κ| * 256 ≤
          |(Δ : ℝ)| * q * (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) / 32 := by
        linarith [hbig]
      linarith [mul_le_mul_of_nonneg_right hstep hTnn]
    -- the logarithm difference in terms of the moduli
    have hζpos : (0 : ℝ) < ‖ζ‖ := lt_trans (div_pos hqpos (by norm_num)) hmodζ
    have hwpos : (0 : ℝ) < ‖w‖ := lt_trans (div_pos hqpos (by norm_num)) hmodw
    have hmodmin : q / 256 ≤ min ‖ζ‖ ‖w‖ :=
      le_min (le_of_lt hmodζ) (le_of_lt hmodw)
    have hlogmod0 := far_log_modulus (x := ‖ζ‖) (y := ‖w‖) (r := q / 256)
      (t := S + ‖w - p‖) hζpos hwpos (div_pos hqpos (by norm_num)) hmodmin hzabs
    have hlogmod : |Real.log ‖ζ‖ - Real.log ‖w‖| ≤
        Real.log (1 + 256 * (S + ‖w - p‖) / q) := by
      have hconv : Real.log (1 + (S + ‖w - p‖) / (q / 256)) =
          Real.log (1 + 256 * (S + ‖w - p‖) / q) := by
        congr 1
        field_simp [hqne]
      rw [hconv] at hlogmod0
      exact hlogmod0
    have hXnn : (0 : ℝ) ≤ 256 * (S + ‖w - p‖) / q :=
      div_nonneg (mul_nonneg (by norm_num) hTnn) hqpos.le
    have hscale := far_log_le_scaled (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))
      (256 * (S + ‖w - p‖) / q) hc'1 hXnn
    have hre : ((κ : ℂ) * (L ζ - L w)).re = κ * ((L ζ - L w).re) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    calc ((κ : ℂ) * (L ζ - L w)).re
        = κ * ((L ζ - L w).re) := hre
      _ = κ * (Real.log ‖ζ‖ - Real.log ‖w‖) := by rw [hreζw]
      _ ≤ |κ| * |Real.log ‖ζ‖ - Real.log ‖w‖| := by
          have h1 := abs_mul κ (Real.log ‖ζ‖ - Real.log ‖w‖)
          have h2 := le_abs_self (κ * (Real.log ‖ζ‖ - Real.log ‖w‖))
          rw [h1] at h2
          exact h2
      _ ≤ |κ| * Real.log (1 + 256 * (S + ‖w - p‖) / q) :=
          mul_le_mul_of_nonneg_left hlogmod hκnn
      _ ≤ |κ| * (Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) +
          (256 * (S + ‖w - p‖) / q) /
            (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) :=
          mul_le_mul_of_nonneg_left hscale hκnn
      _ = |κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) +
          |κ| * ((256 * (S + ‖w - p‖) / q) /
            (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) := by ring
      _ ≤ |κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) +
          (|(Δ : ℝ)| / 32) * (S + ‖w - p‖) := by linarith [hrem]
  by_cases hcase : |κ| ≤ K * |(Δ : ℝ)|
  · -- the ratio case: both coefficient parts run at the polygon rate
    rw [if_pos hcase]
    have hcoefb : (|(Δ : ℝ)| * ‖γ‖ + |κ|) * ‖L ζ - L w‖ ≤
        |(Δ : ℝ)| * (S / 16 + ‖w - p‖ / 143360) := by
      have t1 : |(Δ : ℝ)| * ‖γ‖ + |κ| ≤ 2 * (|(Δ : ℝ)| * (q / 8192)) := by
        have u1 : |(Δ : ℝ)| * ‖γ‖ ≤ |(Δ : ℝ)| * (q / 8192) :=
          mul_le_mul_of_nonneg_left hgn hA0
        have u2 : |κ| ≤ |(Δ : ℝ)| * (q / 8192) := by
          have u3 : |(Δ : ℝ)| * K ≤ |(Δ : ℝ)| * (q / 8192) :=
            mul_le_mul_of_nonneg_left (le_of_lt hKq) hA0
          linarith
        linarith
      have t2 := mul_le_mul_of_nonneg_right t1 (norm_nonneg (L ζ - L w))
      have t3 : 2 * (|(Δ : ℝ)| * (q / 8192)) * ‖L ζ - L w‖ ≤
          |(Δ : ℝ)| * (S / 16 + ‖w - p‖ / 143360) := by
        have u4 := mul_le_mul_of_nonneg_left hLζw
          (show (0 : ℝ) ≤ 2 * (|(Δ : ℝ)| * (q / 8192)) by nlinarith [hA0, hqpos])
        have u5 : 2 * (|(Δ : ℝ)| * (q / 8192)) * (256 * S / q + ‖w - p‖ / (35 * q)) =
            |(Δ : ℝ)| * (S / 16 + ‖w - p‖ / 143360) := by
          field_simp [hqne]
          ring
        linarith [u4, u5]
      linarith [t2, t3]
    have h1 := hcoeff (L ζ - L w)
    calc (Δ : ℝ) * ((ζ - w).re) + (((Δ : ℂ) * γ + (κ : ℂ)) * (L ζ - L w)).re
        ≤ -|(Δ : ℝ)| * (S / 4 + ‖w - p‖ / 16) +
            |(Δ : ℝ)| * (S / 16 + ‖w - p‖ / 143360) := add_le_add hdrift (h1.trans hcoefb)
      _ ≤ -(|(Δ : ℝ)| / 8) * S + (|(Δ : ℝ)| / 32) * S +
            -(|(Δ : ℝ)| * ‖w - p‖ / 32) := by nlinarith [hAS, hAℓ]
  · -- the general case: split the coefficient and absorb the kappa logarithm
    rw [if_neg hcase]
    rw [hsplit]
    calc (Δ : ℝ) * ((ζ - w).re) +
            (((Δ : ℂ) * γ * (L ζ - L w)).re + ((κ : ℂ) * (L ζ - L w)).re)
        ≤ -|(Δ : ℝ)| * (S / 4 + ‖w - p‖ / 16) +
            (|(Δ : ℝ)| * (S / 32 + ‖w - p‖ / 286720) +
              (|κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) + (|(Δ : ℝ)| / 32) * (S + ‖w - p‖))) :=
              add_le_add hdrift (add_le_add hγpart hκpart)
      _ ≤ -(|(Δ : ℝ)| / 8) * S + (|(Δ : ℝ)| / 32) * S +
            (|(Δ : ℝ)| + |κ| + |κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) :=
            by nlinarith [hAS, hAℓ, hA0, hκnn]

set_option maxHeartbeats 4000000 in
/-- The main assembly: the chain of `far_chain` and the far segment of
`residual_far_segment` bound the zero-data inverse at a far-ball target outside the
polygon, uniformly in the side, the clocks and the anchor. -/
private lemma far_kernel_assembly
    (K : ℝ) (Δ : ℤ) (hΔ : Δ ≠ 0) (κ lamL lamR rate : ℝ) (hlamL : 0 ≤ lamL) (hlamR : 0 ≤ lamR)
    (G : AdditiveLateralGeometry) (hG : StandardGeometry G) (upper : Bool) (q R ε : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R) (hε : ε = -1 ∨ ε = 1)
    (hΔε : (Δ : ℝ) * ε = -|(Δ : ℝ)|)
    (hwv1 : residualWeight G upper q R lamL lamR (((ε * (G.factor * R)) : ℝ) : ℂ) = 1)
    (hrate : (if 0 < Δ then lamR else lamL) = rate)
    (hvS : residualStartVertex G R Δ = (((ε * (G.factor * R)) : ℝ) : ℂ))
    (hrate0 : 0 ≤ rate)
    (hqbig : 8192 * (1 + K) + 2 ≤ q)
    (hfarweight : ∀ z ∈ Metric.ball (-(((ε * (G.factor * R)) : ℝ) : ℂ)) G.vertexRadius,
      residualWeight G upper q R lamL lamR z ≤ Real.exp (rate / 16))
    (γ : ℂ) (hgn : ‖γ‖ ≤ q / 8192)
    (t f : ℂ → ℂ) (M : ℝ)
    (hfcont : ContinuousOn f (G.domain upper q R))
    (hfM : ∀ w ∈ G.domain upper q R, ‖f w‖ ≤ M * residualWeight G upper q R lamL lamR w)
    (ht : ∀ w ∈ G.domain upper q R,
      HasDerivAt t (f w - ((Δ : ℂ) * (1 + γ / w) + (κ : ℂ) / w) * t w) w)
    (ht0 : t (residualStartVertex G R Δ) = 0)
    (w : ℂ) (hwdom : w ∈ G.domain upper q R)
    (hwball : w ∈ Metric.ball (-(((ε * (G.factor * R)) : ℝ) : ℂ)) G.vertexRadius)
    (hwpoly : w ∉ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) :
    ‖t w‖ ≤ Real.exp (rate / 8) *
      (if |κ| ≤ K * |(Δ : ℝ)| then 64 / |(Δ : ℝ)|
       else 64 * (1 + |(Δ : ℝ)| + 1 / |(Δ : ℝ)|) * Real.exp (|(Δ : ℝ)| + |κ|) *
         Real.exp ((|κ| + 2) * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)))) *
      M * residualWeight G upper q R lamL lamR w := by
  have hthr : (1 : ℝ) < G.threshold := G.threshold_large
  have hqpos : 0 < q := by linarith
  have hRpos : 0 < R := by linarith
  have hcastΔ : ((Δ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hΔ
  have hDa : (0 : ℝ) < |(Δ : ℝ)| := abs_pos.mpr hcastΔ
  have hD1 : (1 : ℝ) ≤ |(Δ : ℝ)| := by
    have h1 : (1 : ℤ) ≤ Δ ∨ Δ ≤ -1 := by omega
    rcases h1 with h1 | h1
    · have h2 : (1 : ℝ) ≤ ((Δ : ℤ) : ℝ) := by exact_mod_cast h1
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ ((Δ : ℤ) : ℝ))]
      exact h2
    · have h2 : ((Δ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast h1
      rw [abs_of_nonpos (by linarith : ((Δ : ℤ) : ℝ) ≤ 0)]
      linarith
  have hq' : G.threshold < q := hq
  have hq1 : (1 : ℝ) < q := G.threshold_large.trans hq
  set L : ℂ → ℂ := G.logarithm upper q R with hLdef
  obtain ⟨hp_poly, hsegball, hslope⟩ :=
    residual_far_segment G hG upper q R hq' hR ε hε w hwball hwpoly
  obtain ⟨B, p, hpdef, hBre, hBpos, hleg0, hleg1, hmono0, hslope0, hmono1, hslope1⟩ :=
    far_chain G hG upper q R ε hq1 hR hε
  rw [← hpdef] at hp_poly hsegball hslope
  set v : ℂ := (((ε * (G.factor * R)) : ℝ) : ℂ) with hvdef
  rw [hvS] at ht0
  have hleg0dom : ∀ τ ∈ Icc (0 : ℝ) 1, v + (τ : ℂ) * (B - v) ∈ G.domain upper q R :=
    fun τ hτ => (hleg0 τ hτ).1
  have hleg0poly : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < τ → v + (τ : ℂ) * (B - v) ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper :=
    fun τ hτ => (hleg0 τ hτ).2
  have hleg1dom : ∀ τ ∈ Icc (0 : ℝ) 1, B + (τ : ℂ) * (p - B) ∈ G.domain upper q R := by
    intro τ hτ
    unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
    exact Or.inl (Or.inl (hleg1 τ hτ))
  have hsegfardom : ∀ τ ∈ Icc (0 : ℝ) 1, p + (τ : ℂ) * (w - p) ∈ G.domain upper q R :=
    fun τ hτ => far_ball_neg_domain G hG upper q R ε hε (hsegball τ hτ)
  have hℓnn : (0 : ℝ) ≤ ‖w - p‖ := norm_nonneg _
  have hdnn : (0 : ℝ) ≤ -(ε * (w - p).re) := by linarith
  have hballp : p ∈ Metric.ball (-(((ε * (G.factor * R)) : ℝ) : ℂ)) G.vertexRadius := by
    rw [Metric.mem_ball, dist_comm]
    have h0 := hsegball 0 ⟨le_rfl, zero_le_one⟩
    rw [Metric.mem_ball, dist_comm, Complex.ofReal_zero, zero_mul, add_zero] at h0
    exact h0
  have hℓlt : ‖w - p‖ < 1 / 8 := by
    have h1 : dist w p ≤ dist w (-(((ε * (G.factor * R)) : ℝ) : ℂ)) +
        dist (-(((ε * (G.factor * R)) : ℝ) : ℂ)) p := dist_triangle w _ _
    have hw1 : dist w (-(((ε * (G.factor * R)) : ℝ) : ℂ)) < 1 / 16 := by
      rw [show G.vertexRadius = 1 / 16 from hG.2.2.2.2.1] at hwball
      exact Metric.mem_ball.mp hwball
    have hp1 : dist (-(((ε * (G.factor * R)) : ℝ) : ℂ)) p < 1 / 16 := by
      rw [show G.vertexRadius = 1 / 16 from hG.2.2.2.2.1] at hballp
      rw [dist_comm]
      exact Metric.mem_ball.mp hballp
    have hw2 : ‖w - p‖ = dist w p := (dist_eq_norm w p).symm
    rw [hw2]
    linarith
  -- the weight facts
  have hwge1 : (1 : ℝ) ≤ residualWeight G upper q R lamL lamR w := by
    have hLnn : (0 : ℝ) ≤ residualLeftExcess G upper q R w := by
      unfold residualLeftExcess
      split
      · exact norm_nonneg _
      · exact le_refl _
    have hRnn : (0 : ℝ) ≤ residualRightExcess G upper q R w := by
      unfold residualRightExcess
      split
      · exact norm_nonneg _
      · exact le_refl _
    unfold residualWeight
    exact Real.one_le_exp (add_nonneg (mul_nonneg hlamL hLnn) (mul_nonneg hlamR hRnn))
  have hM0 : (0 : ℝ) ≤ M := by
    have h1 := hfM w hwdom
    have h2 : (0 : ℝ) < residualWeight G upper q R lamL lamR w := Real.exp_pos _
    nlinarith [h1, h2, hwge1, norm_nonneg (f w)]
  have hpolyweight : ∀ z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper,
      residualWeight G upper q R lamL lamR z = 1 := by
    intro z hz
    unfold residualWeight residualLeftExcess residualRightExcess
    rw [if_neg (fun h => h.2 hz), if_neg (fun h => h.2 hz)]
    simp
  -- the modulus facts
  have hmoddom : ∀ z ∈ G.domain upper q R, q / 256 < ‖z‖ := far_domain_norm G hG upper q R hq' hR
  have hmodfar : ∀ z ∈ Metric.ball (-(((ε * (G.factor * R)) : ℝ) : ℂ)) G.vertexRadius,
      35 * q ≤ ‖z‖ := far_ball_norm G hG upper q R ε hq1 hR hε
  -- the logarithm differences along the three pieces
  have hlogBP : ‖L p - L B‖ ≤ ‖p - B‖ / (q / 256) ∧
      (L p - L B).re = Real.log ‖p‖ - Real.log ‖B‖ := by
    have hr : (0 : ℝ) < q / 256 := div_pos hqpos (by norm_num)
    exact residual_log_segment G upper q R hq' hR hr hleg1dom
      (fun σ hσ => le_of_lt (hmoddom _ (hleg1dom σ hσ)))
  have hlogsub0 : ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ σ ∈ Icc (0 : ℝ) 1,
      (v + (τ : ℂ) * (B - v)) + (σ : ℂ) * (B - (v + (τ : ℂ) * (B - v))) ∈
        G.domain upper q R := by
    intro τ hτ σ hσ
    have hmem := hleg0dom (τ + σ * (1 - τ)) ⟨by nlinarith [hτ.1, hτ.2, hσ.1, hσ.2], by nlinarith [hτ.1, hτ.2, hσ.1, hσ.2]⟩
    have hpt : (v + (τ : ℂ) * (B - v)) + (σ : ℂ) * (B - (v + (τ : ℂ) * (B - v))) =
        v + (((τ + σ * (1 - τ)) : ℝ) : ℂ) * (B - v) := by
      push_cast
      field_simp
      ring
    rw [hpt]
    exact hmem
  have hnormBζ : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖B - (v + (τ : ℂ) * (B - v))‖ = (1 - τ) * ‖B - v‖ := by
    intro τ hτ
    have hEq : B - (v + (τ : ℂ) * (B - v)) = (((1 - τ : ℝ) : ℂ)) * (B - v) := by
      push_cast
      field_simp
      ring
    have hnn : (0 : ℝ) ≤ 1 - τ := by nlinarith [hτ.1, hτ.2]
    have h1 : ‖(((1 - τ : ℝ) : ℂ))‖ = 1 - τ := by
      rw [Complex.norm_real]
      exact abs_of_nonneg hnn
    rw [hEq, Complex.norm_mul, h1]
  have hlogL0 : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖L B - L (v + (τ : ℂ) * (B - v))‖ ≤ ((1 - τ) * ‖B - v‖) / (q / 256) := by
    intro τ hτ
    have hr : (0 : ℝ) < q / 256 := div_pos hqpos (by norm_num)
    have h := residual_log_segment G upper q R hq' hR hr (hlogsub0 τ hτ)
      (fun σ hσ => le_of_lt (hmoddom _ (hlogsub0 τ hτ σ hσ)))
    rw [hnormBζ τ hτ] at h
    exact h.1
  have hreL0 : ∀ τ ∈ Icc (0 : ℝ) 1,
      (L (v + (τ : ℂ) * (B - v)) - L p).re = Real.log ‖v + (τ : ℂ) * (B - v)‖ - Real.log ‖p‖ := by
    intro τ hτ
    have hr : (0 : ℝ) < q / 256 := div_pos hqpos (by norm_num)
    have h0 := residual_log_segment G upper q R hq' hR hr (hlogsub0 τ hτ)
      (fun σ hσ => le_of_lt (hmoddom _ (hlogsub0 τ hτ σ hσ)))
    rw [← hLdef] at h0
    have hEq : L (v + (τ : ℂ) * (B - v)) - L p =
        -((L B - L (v + (τ : ℂ) * (B - v))) + (L p - L B)) := by ring
    rw [hEq, Complex.neg_re, Complex.add_re, h0.2, hlogBP.2]
    ring
  have hlogsub1 : ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ σ ∈ Icc (0 : ℝ) 1,
      (B + (τ : ℂ) * (p - B)) + (σ : ℂ) * (p - (B + (τ : ℂ) * (p - B))) ∈
        G.domain upper q R := by
    intro τ hτ σ hσ
    have hmem := hleg1dom (τ + σ * (1 - τ)) ⟨by nlinarith [hτ.1, hτ.2, hσ.1, hσ.2], by nlinarith [hτ.1, hτ.2, hσ.1, hσ.2]⟩
    have hpt : (B + (τ : ℂ) * (p - B)) + (σ : ℂ) * (p - (B + (τ : ℂ) * (p - B))) =
        B + (((τ + σ * (1 - τ)) : ℝ) : ℂ) * (p - B) := by
      push_cast
      field_simp
      ring
    rw [hpt]
    exact hmem
  have hlogL1 : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖L p - L (B + (τ : ℂ) * (p - B))‖ ≤ ((1 - τ) * ‖p - B‖) / (q / 256) ∧
      (L p - L (B + (τ : ℂ) * (p - B))).re =
        Real.log ‖p‖ - Real.log ‖B + (τ : ℂ) * (p - B)‖ := by
    intro τ hτ
    have hr : (0 : ℝ) < q / 256 := div_pos hqpos (by norm_num)
    have h := residual_log_segment G upper q R hq' hR hr (hlogsub1 τ hτ)
      (fun σ hσ => le_of_lt (hmoddom _ (hlogsub1 τ hτ σ hσ)))
    rw [← hLdef] at h
    have hnorm : ‖p - (B + (τ : ℂ) * (p - B))‖ = (1 - τ) * ‖p - B‖ := by
      have hEq : p - (B + (τ : ℂ) * (p - B)) = (((1 - τ : ℝ) : ℂ)) * (p - B) := by
        push_cast
        field_simp
        ring
      have hnn : (0 : ℝ) ≤ 1 - τ := by nlinarith [hτ.1, hτ.2]
      have h1 : ‖(((1 - τ : ℝ) : ℂ))‖ = 1 - τ := by
        rw [Complex.norm_real]
        exact abs_of_nonneg hnn
      rw [hEq, Complex.norm_mul, h1]
    rw [hnorm] at h
    exact h
  have hlogPW : ‖L w - L p‖ ≤ ‖w - p‖ / (35 * q) := by
    have hr : (0 : ℝ) < 35 * q := by nlinarith
    have h := residual_log_segment G upper q R hq' hR hr hsegfardom
      (fun σ hσ => hmodfar _ (hsegball σ hσ))
    rw [← hLdef] at h
    exact h.1
  have hlogfar : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖L w - L (p + (τ : ℂ) * (w - p))‖ ≤ ((1 - τ) * ‖w - p‖) / (35 * q) := by
    intro τ hτ
    have hpt : ∀ σ : ℝ, (p + (τ : ℂ) * (w - p)) + (σ : ℂ) * (w - (p + (τ : ℂ) * (w - p))) =
        p + (((τ + σ * (1 - τ)) : ℝ) : ℂ) * (w - p) := by
      intro σ
      push_cast
      field_simp
      ring
    have hseg : ∀ σ ∈ Icc (0 : ℝ) 1, (p + (τ : ℂ) * (w - p)) + (σ : ℂ) *
        (w - (p + (τ : ℂ) * (w - p))) ∈ G.domain upper q R := by
      intro σ hσ
      rw [hpt σ]
      exact hsegfardom (τ + σ * (1 - τ)) ⟨by nlinarith [hτ.1, hτ.2, hσ.1, hσ.2], by nlinarith [hτ.1, hτ.2, hσ.1, hσ.2]⟩
    have hball : ∀ σ ∈ Icc (0 : ℝ) 1, (p + (τ : ℂ) * (w - p)) + (σ : ℂ) *
        (w - (p + (τ : ℂ) * (w - p))) ∈
        Metric.ball (-(((ε * (G.factor * R)) : ℝ) : ℂ)) G.vertexRadius := by
      intro σ hσ
      rw [hpt σ]
      exact hsegball (τ + σ * (1 - τ)) ⟨by nlinarith [hτ.1, hτ.2, hσ.1, hσ.2], by nlinarith [hτ.1, hτ.2, hσ.1, hσ.2]⟩
    have hr : (0 : ℝ) < 35 * q := by nlinarith
    have h := residual_log_segment G upper q R hq' hR hr hseg
      (fun σ hσ => hmodfar _ (hball σ hσ))
    rw [← hLdef] at h
    have hnorm : ‖w - (p + (τ : ℂ) * (w - p))‖ = (1 - τ) * ‖w - p‖ := by
      have hEq : w - (p + (τ : ℂ) * (w - p)) = (((1 - τ : ℝ) : ℂ)) * (w - p) := by
        push_cast
        field_simp
        ring
      have hnn : (0 : ℝ) ≤ 1 - τ := by nlinarith [hτ.1, hτ.2]
      have h1 : ‖(((1 - τ : ℝ) : ℂ))‖ = 1 - τ := by
        rw [Complex.norm_real]
        exact abs_of_nonneg hnn
      rw [hEq, Complex.norm_mul, h1]
    rw [hnorm] at h
    exact h.1
  -- H and its derivative
  have hH : ∀ z ∈ G.domain upper q R,
      HasDerivAt (fun z => Complex.exp ((Δ : ℂ) * (z + γ * L z) + (κ : ℂ) * L z) * t z)
        (Complex.exp ((Δ : ℂ) * (z + γ * L z) + (κ : ℂ) * L z) * f z) z := by
    intro z hz
    have hraw := residual_integrating_factor G upper q R hq' hR Δ κ γ t f ht z hz
    rw [← hLdef] at hraw
    exact hraw
  have hLcont : ContinuousOn L (G.domain upper q R) := (G.analytic upper q R hq' hR).continuousOn
  have hcont : ContinuousOn (fun z => Complex.exp ((Δ : ℂ) * (z + γ * L z) + (κ : ℂ) * L z) * f z)
      (G.domain upper q R) := by
    have hΦcont : ContinuousOn (fun z => (Δ : ℂ) * (z + γ * L z) + (κ : ℂ) * L z)
        (G.domain upper q R) :=
      (continuousOn_const.mul (continuousOn_id.add (continuousOn_const.mul hLcont))).add
        (continuousOn_const.mul hLcont)
    exact (Complex.continuous_exp.comp_continuousOn hΦcont).mul hfcont
  have hHv : (fun z => Complex.exp ((Δ : ℂ) * (z + γ * L z) + (κ : ℂ) * L z) * t z) v = 0 := by
    show Complex.exp ((Δ : ℂ) * (v + γ * L v) + (κ : ℂ) * L v) * t v = 0
    rw [ht0, mul_zero]
  -- the coefficient bound
  have hcoeff : ∀ X : ℂ, (((Δ : ℂ) * γ + (κ : ℂ)) * X).re ≤ (|(Δ : ℝ)| * ‖γ‖ + |κ|) * ‖X‖ := by
    intro X
    have hcast : ‖((Δ : ℤ) : ℂ)‖ = |((Δ : ℤ) : ℝ)| := by
      simp [Complex.norm_real]
    have hnorm : ‖(Δ : ℂ) * γ + (κ : ℂ)‖ ≤ |(Δ : ℝ)| * ‖γ‖ + |κ| := by
      have hcastκ : ‖((κ : ℝ) : ℂ)‖ = |κ| := by simp [Complex.norm_real]
      calc ‖(Δ : ℂ) * γ + (κ : ℂ)‖ ≤ ‖(Δ : ℂ) * γ‖ + ‖(κ : ℂ)‖ := norm_add_le _ _
        _ = |(Δ : ℝ)| * ‖γ‖ + |κ| := by rw [norm_mul, hcast, hcastκ]
    exact (far_re_le_norm_mul _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  -- the exponent identity
  have hΦre : ∀ z1 z2 : ℂ,
      (((Δ : ℂ) * (z1 + γ * L z1) + (κ : ℂ) * L z1 -
        ((Δ : ℂ) * (z2 + γ * L z2) + (κ : ℂ) * L z2)).re) =
      (Δ : ℝ) * (z1 - z2).re +
        (((Δ : ℂ) * γ + (κ : ℂ)) * (L z1 - L z2)).re := by
    intro z1 z2
    have hA : (((Δ : ℂ)) * (z1 - z2)).re = (Δ : ℝ) * (z1 - z2).re := by
      push_cast
      simp [Complex.mul_re]
    have hEq : (Δ : ℂ) * (z1 + γ * L z1) + (κ : ℂ) * L z1 -
        ((Δ : ℂ) * (z2 + γ * L z2) + (κ : ℂ) * L z2) =
        (Δ : ℂ) * (z1 - z2) + ((Δ : ℂ) * γ + (κ : ℂ)) * (L z1 - L z2) := by
      push_cast
      ring
    rw [hEq, Complex.add_re, hA]
  -- the weights along the pieces
  have hrateexp : Real.exp (rate / 16) ≤ Real.exp (rate / 8) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hrate0]
  have hM'wt : ∀ z ∈ G.domain upper q R,
      residualWeight G upper q R lamL lamR z ≤ Real.exp (rate / 8) →
      ‖f z‖ ≤ M * Real.exp (rate / 8) * residualWeight G upper q R lamL lamR w := by
    intro z hz hzh
    have h1 := hfM z hz
    calc ‖f z‖ ≤ M * residualWeight G upper q R lamL lamR z := h1
      _ ≤ M * Real.exp (rate / 8) := mul_le_mul_of_nonneg_left hzh hM0
      _ = M * Real.exp (rate / 8) * 1 := by ring
      _ ≤ M * Real.exp (rate / 8) * residualWeight G upper q R lamL lamR w :=
          mul_le_mul_of_nonneg_left hwge1 (mul_nonneg hM0 (Real.exp_pos _).le)
  have hwt0 : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖f (v + (τ : ℂ) * (B - v))‖ ≤
        M * Real.exp (rate / 8) * residualWeight G upper q R lamL lamR w := by
    intro τ hτ
    by_cases hτ0 : τ = 0
    · rw [hτ0, Complex.ofReal_zero, zero_mul, add_zero]
      have hvdom := hleg0dom 0 ⟨le_rfl, zero_le_one⟩
      rw [Complex.ofReal_zero, zero_mul, add_zero] at hvdom
      refine hM'wt v hvdom ?_
      rw [hwv1]
      exact Real.one_le_exp (by linarith)
    · refine hM'wt _ (hleg0dom τ hτ) ?_
      rw [hpolyweight _ (hleg0poly τ hτ (lt_of_le_of_ne hτ.1 (Ne.symm hτ0)))]
      exact Real.one_le_exp (by linarith)
  have hwt1 : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖f (B + (τ : ℂ) * (p - B))‖ ≤
        M * Real.exp (rate / 8) * residualWeight G upper q R lamL lamR w := by
    intro τ hτ
    refine hM'wt _ (hleg1dom τ hτ) ?_
    rw [hpolyweight _ (hleg1 τ hτ)]
    exact Real.one_le_exp (by linarith [hrate0])
  have hwtfar : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖f (p + (τ : ℂ) * (w - p))‖ ≤
        M * Real.exp (rate / 8) * residualWeight G upper q R lamL lamR w :=
    fun τ hτ => hM'wt _ (hsegfardom τ hτ) ((hfarweight _ (hsegball τ hτ)).trans hrateexp)
  -- geometric re-identities on the legs
  have hεabs : ∀ x : ℝ, |ε * x| = |x| := by
    intro x
    rcases hε with rfl | rfl
    · rw [neg_one_mul, abs_neg]
    · rw [one_mul]
  have hsl0 : ‖B - v‖ ≤ 4 * (-(ε * ((B - v).re))) := by
    have habs : |((B - v).re)| = -(ε * ((B - v).re)) := by
      rw [← hεabs ((B - v).re)]
      rcases le_total 0 (ε * ((B - v).re)) with h1 | h1
      · rw [abs_of_nonneg h1]
        linarith [hmono0]
      · rw [abs_of_nonpos h1]
    have h := hslope0
    rw [habs] at h
    exact h
  have hsl1 : ‖p - B‖ ≤ 4 * (-(ε * ((p - B).re))) := by
    have habs : |((p - B).re)| = -(ε * ((p - B).re)) := by
      rw [← hεabs ((p - B).re)]
      rcases le_total 0 (ε * ((p - B).re)) with h1 | h1
      · rw [abs_of_nonneg h1]
        linarith [hmono1]
      · rw [abs_of_nonpos h1]
    have h := hslope1
    rw [habs] at h
    exact h
  have hA' : (0 : ℝ) ≤ -(ε * ((B - v).re)) := by
    have := hmono0
    linarith
  have hB' : (0 : ℝ) ≤ -(ε * ((p - B).re)) := by
    have := hmono1
    linarith
  have hsub0 : ∀ τ ∈ Icc (0 : ℝ) 1,
      ε * ((v + (τ : ℂ) * (B - v)) - p).re =
        (1 - τ) * (-(ε * ((B - v).re))) + (-(ε * ((p - B).re))) := by
    intro τ hτ
    have hEq : (v + (τ : ℂ) * (B - v)) - p =
        (((1 - τ : ℝ) : ℂ) * (v - B)) + (B - p) := by
      push_cast
      field_simp
      ring
    rw [hEq]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
    ring
  have hsub1 : ∀ τ ∈ Icc (0 : ℝ) 1,
      ε * ((B + (τ : ℂ) * (p - B)) - p).re =
        (1 - τ) * (-(ε * ((p - B).re))) := by
    intro τ hτ
    have hEq : (B + (τ : ℂ) * (p - B)) - p = (((1 - τ : ℝ) : ℂ) * (B - p)) := by
      push_cast
      field_simp
      ring
    rw [hEq]
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero]
    ring
  have hu0 : ∀ τ ∈ Icc (0 : ℝ) 1,
      (1 - τ) * ‖B - v‖ + ‖p - B‖ ≤
        4 * (ε * ((v + (τ : ℂ) * (B - v)) - p).re) := by
    intro τ hτ
    have hrew := hsub0 τ hτ
    have hτnn : (0 : ℝ) ≤ 1 - τ := by nlinarith [hτ.1, hτ.2]
    nlinarith [hsl0, hsl1, hrew, hτnn, hA', hB']
  have hu1 : ∀ τ ∈ Icc (0 : ℝ) 1,
      (1 - τ) * ‖p - B‖ ≤ 4 * (ε * ((B + (τ : ℂ) * (p - B)) - p).re) := by
    intro τ hτ
    have hrew := hsub1 τ hτ
    have hτnn : (0 : ℝ) ≤ 1 - τ := by nlinarith [hτ.1, hτ.2]
    nlinarith [hsl1, hrew, hτnn, hB']
  have hnrc : ∀ r : ℝ, ‖(((r : ℝ) : ℂ))‖ = |r| := by
    intro r
    exact Complex.norm_real r
  have hζ0p : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖(v + (τ : ℂ) * (B - v)) - p‖ ≤ (1 - τ) * ‖B - v‖ + ‖p - B‖ := by
    intro τ hτ
    have hEq1 : (v + (τ : ℂ) * (B - v)) - p =
        ((v + (τ : ℂ) * (B - v)) - B) + (B - p) := by ring
    have hEq2 : (v + (τ : ℂ) * (B - v)) - B = (((τ - 1 : ℝ) : ℂ)) * (B - v) := by
      push_cast
      field_simp
      ring
    have habs : |τ - 1| = 1 - τ := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (by nlinarith [hτ.1, hτ.2] : (0 : ℝ) ≤ 1 - τ)
    have hEq3 : ‖(((τ - 1 : ℝ) : ℂ)) * (B - v)‖ = (1 - τ) * ‖B - v‖ := by
      rw [Complex.norm_mul, hnrc, habs]
    have hE : ‖B - p‖ = ‖p - B‖ := by
      have hnn : (B - p : ℂ) = -((p - B : ℂ)) := by ring
      rw [hnn, norm_neg]
    rw [hEq1, hEq2]
    calc ‖(((τ - 1 : ℝ) : ℂ)) * (B - v) + (B - p)‖
        ≤ ‖(((τ - 1 : ℝ) : ℂ)) * (B - v)‖ + ‖B - p‖ := norm_add_le _ _
      _ = (1 - τ) * ‖B - v‖ + ‖p - B‖ := by rw [hEq3, hE]
  have hζ1p : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖(B + (τ : ℂ) * (p - B)) - p‖ = (1 - τ) * ‖p - B‖ := by
    intro τ hτ
    have hEq2 : (B + (τ : ℂ) * (p - B)) - p = (((τ - 1 : ℝ) : ℂ)) * (p - B) := by
      push_cast
      field_simp
      ring
    have habs : |τ - 1| = 1 - τ := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (by nlinarith [hτ.1, hτ.2] : (0 : ℝ) ≤ 1 - τ)
    rw [hEq2, Complex.norm_mul, hnrc, habs]
  have hdℓ : ‖w - p‖ ≤ 16 * (-(ε * ((w - p).re))) := by
    have hnn : -(16 * (ε * ((w - p).re))) = 16 * (-(ε * ((w - p).re))) := by ring
    linarith [hslope, hnn]
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hnsub : ∀ x y : ℂ, ‖x - y‖ = ‖y - x‖ := by
    intro x y
    rw [show x - y = -(y - x) from by ring, norm_neg]
  -- the real part of the logarithm jump over the far segment
  have hreLW : (L w - L p).re = Real.log ‖w‖ - Real.log ‖p‖ := by
    have hr : (0 : ℝ) < 35 * q := by nlinarith
    have h := residual_log_segment G upper q R hq' hR hr hsegfardom
      (fun σ hσ => hmodfar _ (hsegball σ hσ))
    rw [← hLdef] at h
    exact h.2
  -- the drift identities along the three legs
  have hdrift0 : ∀ τ ∈ Icc (0 : ℝ) 1,
      (Δ : ℝ) * (((v + (τ : ℂ) * (B - v)) - w).re) =
        -|(Δ : ℝ)| * (ε * (((v + (τ : ℂ) * (B - v)) - p).re) +
          (-(ε * ((w - p).re)))) := by
    intro τ hτ
    have hE1 : ε * (((v + (τ : ℂ) * (B - v)) - w).re) =
        ε * (((v + (τ : ℂ) * (B - v)) - p).re) + (-(ε * ((w - p).re))) := by
      have hE1a : ((v + (τ : ℂ) * (B - v)) - w).re =
          ((v + (τ : ℂ) * (B - v)) - p).re + (p - w).re := by
        simp only [Complex.sub_re]
        ring
      have hE1b : ε * ((p - w).re) = -(ε * ((w - p).re)) := by
        have hpw : (p - w : ℂ) = -(w - p) := by ring
        rw [hpw, Complex.neg_re]
        ring
      rw [hE1a, mul_add, hE1b]
    have hE2 : ((v + (τ : ℂ) * (B - v)) - w).re =
        ε * (ε * (((v + (τ : ℂ) * (B - v)) - p).re) + (-(ε * ((w - p).re)))) := by
      rw [← hE1, ← mul_assoc, hε2, one_mul]
    rw [hE2, ← mul_assoc, hΔε]
  have hdrift1 : ∀ τ ∈ Icc (0 : ℝ) 1,
      (Δ : ℝ) * (((B + (τ : ℂ) * (p - B)) - w).re) =
        -|(Δ : ℝ)| * (ε * (((B + (τ : ℂ) * (p - B)) - p).re) +
          (-(ε * ((w - p).re)))) := by
    intro τ hτ
    have hE1 : ε * (((B + (τ : ℂ) * (p - B)) - w).re) =
        ε * (((B + (τ : ℂ) * (p - B)) - p).re) + (-(ε * ((w - p).re))) := by
      have hE1a : ((B + (τ : ℂ) * (p - B)) - w).re =
          ((B + (τ : ℂ) * (p - B)) - p).re + (p - w).re := by
        simp only [Complex.sub_re]
        ring
      have hE1b : ε * ((p - w).re) = -(ε * ((w - p).re)) := by
        have hpw : (p - w : ℂ) = -(w - p) := by ring
        rw [hpw, Complex.neg_re]
        ring
      rw [hE1a, mul_add, hE1b]
    have hE2 : ((B + (τ : ℂ) * (p - B)) - w).re =
        ε * (ε * (((B + (τ : ℂ) * (p - B)) - p).re) + (-(ε * ((w - p).re)))) := by
      rw [← hE1, ← mul_assoc, hε2, one_mul]
    rw [hE2, ← mul_assoc, hΔε]
  have hdriftf : ∀ τ ∈ Icc (0 : ℝ) 1,
      (Δ : ℝ) * (((p + (τ : ℂ) * (w - p)) - w).re) =
        -|(Δ : ℝ)| * ((1 - τ) * (-(ε * ((w - p).re)))) := by
    intro τ hτ
    have hE1 : ε * (((p + (τ : ℂ) * (w - p)) - w).re) =
        (1 - τ) * (-(ε * ((w - p).re))) := by
      have hE1a : ((p + (τ : ℂ) * (w - p)) - w).re = ((τ : ℝ) - 1) * (w - p).re := by
        have hEq : (p + (τ : ℂ) * (w - p)) - w = (((τ : ℝ) - 1 : ℝ) : ℂ) * (w - p) := by
          push_cast
          field_simp
          ring
        rw [hEq]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hE1a]
      ring
    have hE2 : ((p + (τ : ℂ) * (w - p)) - w).re =
        ε * ((1 - τ) * (-(ε * ((w - p).re)))) := by
      rw [← hE1, ← mul_assoc, hε2, one_mul]
    rw [hE2, ← mul_assoc, hΔε]
  -- the pointwise kernel exponent at any point of the two polygon legs
  -- the pointwise kernel exponent along the first leg
  have hexpleg0 : ∀ τ ∈ Icc (0 : ℝ) 1,
      (((Δ : ℂ) * ((v + (τ : ℂ) * (B - v)) + γ * L (v + (τ : ℂ) * (B - v))) +
          (κ : ℂ) * L (v + (τ : ℂ) * (B - v)) -
          ((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)).re) ≤
        -(|(Δ : ℝ)| / 8) * ((1 - τ) * ‖B - v‖ + ‖p - B‖) +
        (|(Δ : ℝ)| / 32) * ((1 - τ) * ‖B - v‖ + ‖p - B‖) +
        (if |κ| ≤ K * |(Δ : ℝ)| then -(|(Δ : ℝ)| * ‖w - p‖ / 32)
         else |(Δ : ℝ)| + |κ| +
           |κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) := by
    intro τ hτ
    have hτnn : (0 : ℝ) ≤ 1 - τ := by nlinarith [hτ.1, hτ.2]
    have hqne : q ≠ 0 := ne_of_gt hqpos
    have hS : (0 : ℝ) ≤ (1 - τ) * ‖B - v‖ + ‖p - B‖ :=
      add_nonneg (mul_nonneg hτnn (norm_nonneg _)) (norm_nonneg _)
    have hζmod : q / 256 < ‖v + (τ : ℂ) * (B - v)‖ := hmoddom _ (hleg0dom τ hτ)
    have hζwdist : ‖(v + (τ : ℂ) * (B - v)) - w‖ ≤
        ((1 - τ) * ‖B - v‖ + ‖p - B‖) + ‖w - p‖ := by
      have hE : (v + (τ : ℂ) * (B - v)) - w =
          ((v + (τ : ℂ) * (B - v)) - p) + (p - w) := by ring
      rw [hE]
      calc ‖((v + (τ : ℂ) * (B - v)) - p) + (p - w)‖
          ≤ ‖(v + (τ : ℂ) * (B - v)) - p‖ + ‖p - w‖ := norm_add_le _ _
        _ ≤ ((1 - τ) * ‖B - v‖ + ‖p - B‖) + ‖p - w‖ := add_le_add (hζ0p τ hτ) le_rfl
        _ = ((1 - τ) * ‖B - v‖ + ‖p - B‖) + ‖w - p‖ := by rw [hnsub p w]
    have hlogζw : ‖L (v + (τ : ℂ) * (B - v)) - L w‖ ≤
        256 * ((1 - τ) * ‖B - v‖ + ‖p - B‖) / q + ‖w - p‖ / (35 * q) := by
      have h1 : ‖L (v + (τ : ℂ) * (B - v)) - L B‖ ≤ ((1 - τ) * ‖B - v‖) / (q / 256) := by
        rw [hnsub]
        exact hlogL0 τ hτ
      have h2 : ‖L B - L p‖ ≤ ‖p - B‖ / (q / 256) := by
        rw [hnsub]
        exact hlogBP.1
      have h4 : ‖L B - L w‖ ≤ ‖p - B‖ / (q / 256) + ‖w - p‖ / (35 * q) := by
        have hE2 : L B - L w = (L B - L p) + (L p - L w) := by ring
        rw [hE2]
        calc ‖(L B - L p) + (L p - L w)‖
            ≤ ‖L B - L p‖ + ‖L p - L w‖ := norm_add_le _ _
          _ = ‖L B - L p‖ + ‖L w - L p‖ := by rw [hnsub (L p) (L w)]
          _ ≤ ‖p - B‖ / (q / 256) + ‖w - p‖ / (35 * q) := add_le_add h2 hlogPW
      have hE : L (v + (τ : ℂ) * (B - v)) - L w =
          (L (v + (τ : ℂ) * (B - v)) - L B) + (L B - L w) := by ring
      rw [hE]
      calc ‖(L (v + (τ : ℂ) * (B - v)) - L B) + (L B - L w)‖
          ≤ ‖L (v + (τ : ℂ) * (B - v)) - L B‖ + ‖L B - L w‖ := norm_add_le _ _
        _ ≤ ((1 - τ) * ‖B - v‖) / (q / 256) +
            (‖p - B‖ / (q / 256) + ‖w - p‖ / (35 * q)) := add_le_add h1 h4
        _ = 256 * ((1 - τ) * ‖B - v‖ + ‖p - B‖) / q + ‖w - p‖ / (35 * q) := by
            field_simp [hqne]
            ring
    have hreζw : (L (v + (τ : ℂ) * (B - v)) - L w).re =
        Real.log ‖v + (τ : ℂ) * (B - v)‖ - Real.log ‖w‖ := by
      have hE : L (v + (τ : ℂ) * (B - v)) - L w =
          (L (v + (τ : ℂ) * (B - v)) - L p) + (L p - L w) := by ring
      have hneg : (L p - L w).re = -(L w - L p).re := by
        have hpw : (L p - L w : ℂ) = -(L w - L p) := by ring
        rw [hpw, Complex.neg_re]
      rw [hE, Complex.add_re, hreL0 τ hτ, hneg, hreLW]
      ring
    have hdrift := hdrift0 τ hτ
    have hdrift' : (Δ : ℝ) * (((v + (τ : ℂ) * (B - v)) - w).re) ≤
        -|(Δ : ℝ)| * (((1 - τ) * ‖B - v‖ + ‖p - B‖) / 4 + ‖w - p‖ / 16) := by
      have hinner : ((1 - τ) * ‖B - v‖ + ‖p - B‖) / 4 + ‖w - p‖ / 16 ≤
          ε * (((v + (τ : ℂ) * (B - v)) - p).re) + (-(ε * ((w - p).re))) := by
        have hu := hu0 τ hτ
        linarith [hu, hdℓ]
      rw [hdrift]
      exact mul_le_mul_of_nonpos_left hinner (neg_nonpos.mpr hDa.le)
    have hzabs0 : |‖v + (τ : ℂ) * (B - v)‖ - ‖w‖| ≤
        ((1 - τ) * ‖B - v‖ + ‖p - B‖) + ‖w - p‖ := by
      have h1 : ‖v + (τ : ℂ) * (B - v)‖ - ‖w‖ ≤
          ((1 - τ) * ‖B - v‖ + ‖p - B‖) + ‖w - p‖ :=
        (norm_sub_norm_le (v + (τ : ℂ) * (B - v)) w).trans hζwdist
      have h2 : ‖w‖ - ‖v + (τ : ℂ) * (B - v)‖ ≤
          ((1 - τ) * ‖B - v‖ + ‖p - B‖) + ‖w - p‖ := by
        have hflip : ‖w - (v + (τ : ℂ) * (B - v))‖ ≤
            ((1 - τ) * ‖B - v‖ + ‖p - B‖) + ‖w - p‖ := by
          rw [hnsub w (v + (τ : ℂ) * (B - v))]
          exact hζwdist
        exact (norm_sub_norm_le w (v + (τ : ℂ) * (B - v))).trans hflip
      exact abs_le.mpr ⟨by linarith, h1⟩
    exact far_exp_poly K Δ hΔ κ γ L w (v + (τ : ℂ) * (B - v)) p
      ((1 - τ) * ‖B - v‖ + ‖p - B‖) q hq1 hqbig hgn (hmoddom w hwdom) hζmod
      hlogζw hreζw hdrift' hS hzabs0
  -- the pointwise kernel exponent along the second leg
  have hexpleg1 : ∀ τ ∈ Icc (0 : ℝ) 1,
      (((Δ : ℂ) * ((B + (τ : ℂ) * (p - B)) + γ * L (B + (τ : ℂ) * (p - B))) +
          (κ : ℂ) * L (B + (τ : ℂ) * (p - B)) -
          ((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)).re) ≤
        -(|(Δ : ℝ)| / 8) * ((1 - τ) * ‖p - B‖) +
        (|(Δ : ℝ)| / 32) * ((1 - τ) * ‖p - B‖) +
        (if |κ| ≤ K * |(Δ : ℝ)| then -(|(Δ : ℝ)| * ‖w - p‖ / 32)
         else |(Δ : ℝ)| + |κ| +
           |κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) := by
    intro τ hτ
    have hτnn : (0 : ℝ) ≤ 1 - τ := by nlinarith [hτ.1, hτ.2]
    have hqne : q ≠ 0 := ne_of_gt hqpos
    have hS : (0 : ℝ) ≤ (1 - τ) * ‖p - B‖ := mul_nonneg hτnn (norm_nonneg _)
    have hζmod : q / 256 < ‖B + (τ : ℂ) * (p - B)‖ := hmoddom _ (hleg1dom τ hτ)
    have hζwdist : ‖(B + (τ : ℂ) * (p - B)) - w‖ ≤ ((1 - τ) * ‖p - B‖) + ‖w - p‖ := by
      have hE : (B + (τ : ℂ) * (p - B)) - w =
          ((B + (τ : ℂ) * (p - B)) - p) + (p - w) := by ring
      rw [hE]
      calc ‖((B + (τ : ℂ) * (p - B)) - p) + (p - w)‖
          ≤ ‖(B + (τ : ℂ) * (p - B)) - p‖ + ‖p - w‖ := norm_add_le _ _
        _ = (1 - τ) * ‖p - B‖ + ‖w - p‖ := by rw [hζ1p τ hτ, hnsub p w]
    have hlogζw : ‖L (B + (τ : ℂ) * (p - B)) - L w‖ ≤
        256 * ((1 - τ) * ‖p - B‖) / q + ‖w - p‖ / (35 * q) := by
      have h1 : ‖L (B + (τ : ℂ) * (p - B)) - L p‖ ≤ ((1 - τ) * ‖p - B‖) / (q / 256) := by
        rw [hnsub (L (B + (τ : ℂ) * (p - B))) (L p)]
        exact (hlogL1 τ hτ).1
      have hE : L (B + (τ : ℂ) * (p - B)) - L w =
          (L (B + (τ : ℂ) * (p - B)) - L p) + (L p - L w) := by ring
      rw [hE]
      calc ‖(L (B + (τ : ℂ) * (p - B)) - L p) + (L p - L w)‖
          ≤ ‖L (B + (τ : ℂ) * (p - B)) - L p‖ + ‖L p - L w‖ := norm_add_le _ _
        _ = ‖L (B + (τ : ℂ) * (p - B)) - L p‖ + ‖L w - L p‖ :=
              by rw [hnsub (L p) (L w)]
        _ ≤ ((1 - τ) * ‖p - B‖) / (q / 256) + ‖w - p‖ / (35 * q) :=
              add_le_add h1 hlogPW
        _ = 256 * ((1 - τ) * ‖p - B‖) / q + ‖w - p‖ / (35 * q) := by
            field_simp [hqne]
    have hreζw : (L (B + (τ : ℂ) * (p - B)) - L w).re =
        Real.log ‖B + (τ : ℂ) * (p - B)‖ - Real.log ‖w‖ := by
      have hE : L (B + (τ : ℂ) * (p - B)) - L w =
          (L (B + (τ : ℂ) * (p - B)) - L p) + (L p - L w) := by ring
      have hEq : L (B + (τ : ℂ) * (p - B)) - L p =
          -(L p - L (B + (τ : ℂ) * (p - B))) := by ring
      rw [hE, Complex.add_re, hEq, Complex.neg_re, (hlogL1 τ hτ).2]
      have hneg : (L p - L w).re = -(L w - L p).re := by
        have hpw : (L p - L w : ℂ) = -(L w - L p) := by ring
        rw [hpw, Complex.neg_re]
      rw [hneg, hreLW]
      ring
    have hdrift := hdrift1 τ hτ
    have hdrift' : (Δ : ℝ) * (((B + (τ : ℂ) * (p - B)) - w).re) ≤
        -|(Δ : ℝ)| * (((1 - τ) * ‖p - B‖) / 4 + ‖w - p‖ / 16) := by
      have hinner : ((1 - τ) * ‖p - B‖) / 4 + ‖w - p‖ / 16 ≤
          ε * (((B + (τ : ℂ) * (p - B)) - p).re) + (-(ε * ((w - p).re))) := by
        have hu := hu1 τ hτ
        linarith [hu, hdℓ]
      rw [hdrift]
      exact mul_le_mul_of_nonpos_left hinner (neg_nonpos.mpr hDa.le)
    have hzabs1 : |‖B + (τ : ℂ) * (p - B)‖ - ‖w‖| ≤ ((1 - τ) * ‖p - B‖) + ‖w - p‖ := by
      have h1 : ‖B + (τ : ℂ) * (p - B)‖ - ‖w‖ ≤ ((1 - τ) * ‖p - B‖) + ‖w - p‖ :=
        (norm_sub_norm_le (B + (τ : ℂ) * (p - B)) w).trans hζwdist
      have h2 : ‖w‖ - ‖B + (τ : ℂ) * (p - B)‖ ≤ ((1 - τ) * ‖p - B‖) + ‖w - p‖ := by
        have hflip : ‖w - (B + (τ : ℂ) * (p - B))‖ ≤ ((1 - τ) * ‖p - B‖) + ‖w - p‖ := by
          rw [hnsub w (B + (τ : ℂ) * (p - B))]
          exact hζwdist
        exact (norm_sub_norm_le w (B + (τ : ℂ) * (p - B))).trans hflip
      exact abs_le.mpr ⟨by linarith, h1⟩
    exact far_exp_poly K Δ hΔ κ γ L w (B + (τ : ℂ) * (p - B)) p
      ((1 - τ) * ‖p - B‖) q hq1 hqbig hgn (hmoddom w hwdom) hζmod
      hlogζw hreζw hdrift' hS hzabs1
  -- the pointwise kernel exponent along the far segment
  have hexplegfar : ∀ τ ∈ Icc (0 : ℝ) 1,
      (((Δ : ℂ) * ((p + (τ : ℂ) * (w - p)) + γ * L (p + (τ : ℂ) * (w - p))) +
          (κ : ℂ) * L (p + (τ : ℂ) * (w - p)) -
          ((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)).re) ≤
        -(|(Δ : ℝ)| / 16) * ((1 - τ) * ‖w - p‖) +
        (|(Δ : ℝ)| / 32) * ((1 - τ) * ‖w - p‖) +
        (if |κ| ≤ K * |(Δ : ℝ)| then (0 : ℝ)
         else |(Δ : ℝ)| + |κ| +
           |κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) := by
    intro τ hτ
    have hτ0 : (0 : ℝ) ≤ τ := hτ.1
    have hτ1 : τ ≤ 1 := hτ.2
    have hτnn : (0 : ℝ) ≤ 1 - τ := by nlinarith [hτ.1, hτ.2]
    have hqne : q ≠ 0 := ne_of_gt hqpos
    have hKq : K < q / 8192 := by linarith
    have hA0 : (0 : ℝ) ≤ |(Δ : ℝ)| := hDa.le
    have hκnn : (0 : ℝ) ≤ |κ| := abs_nonneg _
    have hℓ : (1 - τ) * ‖w - p‖ ≤ 1 := by
      have h1 : (1 - τ) * ‖w - p‖ ≤ 1 * ‖w - p‖ :=
        mul_le_mul_of_nonneg_right (show (1 : ℝ) - τ ≤ 1 by linarith) (norm_nonneg _)
      linarith [h1, hℓlt]
    have hAX : (0 : ℝ) ≤ |(Δ : ℝ)| * ((1 - τ) * ‖w - p‖) :=
      mul_nonneg hA0 (mul_nonneg hτnn (norm_nonneg _))
    rw [hΦre (p + (τ : ℂ) * (w - p)) w]
    have hdrift' : (Δ : ℝ) * (((p + (τ : ℂ) * (w - p)) - w).re) ≤
        -|(Δ : ℝ)| * (((1 - τ) * ‖w - p‖) / 16) := by
      have hd := hdriftf τ hτ
      have hinner : ((1 - τ) * ‖w - p‖) / 16 ≤ (1 - τ) * (-(ε * ((w - p).re))) := by
        have h2 : ‖w - p‖ / 16 ≤ -(ε * ((w - p).re)) := by linarith [hdℓ]
        have h3 : (1 - τ) * (‖w - p‖ / 16) ≤ (1 - τ) * (-(ε * ((w - p).re))) :=
          mul_le_mul_of_nonneg_left h2 hτnn
        linarith [h3]
      rw [hd]
      exact mul_le_mul_of_nonpos_left hinner (neg_nonpos.mpr hDa.le)
    have hlognorm : ‖L (p + (τ : ℂ) * (w - p)) - L w‖ ≤ ((1 - τ) * ‖w - p‖) / (35 * q) := by
      rw [hnsub (L (p + (τ : ℂ) * (w - p))) (L w)]
      exact hlogfar τ hτ
    by_cases hcase : |κ| ≤ K * |(Δ : ℝ)|
    · -- ratio case: the whole coefficient runs at the far rate
      rw [if_pos hcase]
      have hcoef : (((Δ : ℂ) * γ + (κ : ℂ)) * (L (p + (τ : ℂ) * (w - p)) - L w)).re ≤
          |(Δ : ℝ)| * (((1 - τ) * ‖w - p‖) / 143360) := by
        have h1 := hcoeff (L (p + (τ : ℂ) * (w - p)) - L w)
        have hgn' : |(Δ : ℝ)| * ‖γ‖ + |κ| ≤ 2 * (|(Δ : ℝ)| * (q / 8192)) := by
          have u1 : |(Δ : ℝ)| * ‖γ‖ ≤ |(Δ : ℝ)| * (q / 8192) :=
            mul_le_mul_of_nonneg_left hgn hA0
          have u2 : |κ| ≤ |(Δ : ℝ)| * (q / 8192) := by
            have u3 : |(Δ : ℝ)| * K ≤ |(Δ : ℝ)| * (q / 8192) :=
              mul_le_mul_of_nonneg_left (le_of_lt hKq) hA0
            linarith
          linarith
        have h2 := mul_le_mul_of_nonneg_right hgn'
          (norm_nonneg (L (p + (τ : ℂ) * (w - p)) - L w))
        have h3 : 2 * (|(Δ : ℝ)| * (q / 8192)) * ‖L (p + (τ : ℂ) * (w - p)) - L w‖ ≤
            |(Δ : ℝ)| * (((1 - τ) * ‖w - p‖) / 143360) := by
          have u4 := mul_le_mul_of_nonneg_left hlognorm
            (show (0 : ℝ) ≤ 2 * (|(Δ : ℝ)| * (q / 8192)) by nlinarith [hA0, hqpos])
          have u5 : 2 * (|(Δ : ℝ)| * (q / 8192)) * (((1 - τ) * ‖w - p‖) / (35 * q)) =
              |(Δ : ℝ)| * (((1 - τ) * ‖w - p‖) / 143360) := by
            field_simp [hqne]
            ring
          linarith [u4, u5]
        linarith [h1, h2, h3]
      calc (Δ : ℝ) * (((p + (τ : ℂ) * (w - p)) - w).re) +
              (((Δ : ℂ) * γ + (κ : ℂ)) * (L (p + (τ : ℂ) * (w - p)) - L w)).re
          ≤ -|(Δ : ℝ)| * (((1 - τ) * ‖w - p‖) / 16) +
              |(Δ : ℝ)| * (((1 - τ) * ‖w - p‖) / 143360) := add_le_add hdrift' hcoef
        _ ≤ -(|(Δ : ℝ)| / 16) * ((1 - τ) * ‖w - p‖) +
              (|(Δ : ℝ)| / 32) * ((1 - τ) * ‖w - p‖) + 0 := by nlinarith [hAX]
    · -- general case: the gamma part runs at the far rate, kappa is constant
      rw [if_neg hcase]
      have hcoef : (((Δ : ℂ) * γ + (κ : ℂ)) * (L (p + (τ : ℂ) * (w - p)) - L w)).re ≤
          |(Δ : ℝ)| * (((1 - τ) * ‖w - p‖) / 286720) + |κ| := by
        have h1 := hcoeff (L (p + (τ : ℂ) * (w - p)) - L w)
        have hY1 : (|(Δ : ℝ)| * ‖γ‖) * ‖L (p + (τ : ℂ) * (w - p)) - L w‖ ≤
            |(Δ : ℝ)| * (((1 - τ) * ‖w - p‖) / 286720) := by
          have hAgn : |(Δ : ℝ)| * ‖γ‖ ≤ |(Δ : ℝ)| * (q / 8192) :=
            mul_le_mul_of_nonneg_left hgn hA0
          have hA : (|(Δ : ℝ)| * ‖γ‖) * ‖L (p + (τ : ℂ) * (w - p)) - L w‖ ≤
              (|(Δ : ℝ)| * (q / 8192)) * ‖L (p + (τ : ℂ) * (w - p)) - L w‖ :=
            mul_le_mul_of_nonneg_right hAgn (norm_nonneg _)
          have hB : (|(Δ : ℝ)| * (q / 8192)) * ‖L (p + (τ : ℂ) * (w - p)) - L w‖ ≤
              (|(Δ : ℝ)| * (q / 8192)) * (((1 - τ) * ‖w - p‖) / (35 * q)) :=
            mul_le_mul_of_nonneg_left hlognorm (by nlinarith [hA0, hqpos])
          have hC : (|(Δ : ℝ)| * (q / 8192)) * (((1 - τ) * ‖w - p‖) / (35 * q)) =
              |(Δ : ℝ)| * (((1 - τ) * ‖w - p‖) / 286720) := by
            field_simp [hqne]
            ring
          linarith [hA, hB, hC]
        have hY2 : |κ| * ‖L (p + (τ : ℂ) * (w - p)) - L w‖ ≤ |κ| := by
          have hYle : ‖L (p + (τ : ℂ) * (w - p)) - L w‖ ≤ 1 := by
            have hd : (0 : ℝ) < 35 * q := by nlinarith [hq1]
            have h1 := hlognorm
            rw [le_div_iff₀ hd] at h1
            have hD1 : (1 : ℝ) ≤ 35 * q := by nlinarith [hq1]
            nlinarith [h1, hℓ, hD1, norm_nonneg (L (p + (τ : ℂ) * (w - p)) - L w)]
          nlinarith [hYle, hκnn]
        nlinarith [h1, hY1, hY2]
      have hprod1 : (0 : ℝ) ≤ 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith [abs_nonneg κ]))
          (by linarith [one_div_pos.mpr hDa])
      have hpos : (0 : ℝ) ≤ 1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|) := by
        have h1 : (0 : ℝ) ≤ 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|) := hprod1
        linarith
      have hlogc' : (0 : ℝ) ≤ |κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) := by
        have hc1 : (1 : ℝ) ≤ 1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|) := by
          have h1 : (0 : ℝ) ≤ 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|) := hprod1
          linarith
        have h0 : Real.log (1 : ℝ) ≤ Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) := Real.log_le_log (by norm_num) hc1
        rw [Real.log_one] at h0
        exact mul_nonneg hκnn h0
      linarith [hdrift', hcoef, hAX, hA0, hlogc']
  -- the three leg increments of the primitive
  set M' : ℝ := M * Real.exp (rate / 8) * residualWeight G upper q R lamL lamR w with hM'def
  set Hl : ℂ → ℂ :=
    fun z => Complex.exp ((Δ : ℂ) * (z + γ * L z) + (κ : ℂ) * L z) * t z with hHldef
  have hM'nn : (0 : ℝ) ≤ M' := by
    rw [hM'def]
    exact mul_nonneg (mul_nonneg hM0 (Real.exp_pos _).le) (Real.exp_pos _).le
  have hAne : |(Δ : ℝ)| ≠ 0 := ne_of_gt hDa
  have hA0 : (0 : ℝ) ≤ |(Δ : ℝ)| := hDa.le
  have h16 : (2 : ℝ) / (|(Δ : ℝ)| / 8) = 16 / |(Δ : ℝ)| := by
    field_simp [hAne] <;> ring
  have h32f : (2 : ℝ) / (|(Δ : ℝ)| / 16) = 32 / |(Δ : ℝ)| := by
    field_simp [hAne] <;> ring
  have hb0 := far_leg_bound (Φ := fun ζ => (Δ : ℂ) * (ζ + γ * L ζ) + (κ : ℂ) * L ζ)
      (f := f) (H := Hl) (Ω := G.domain upper q R)
      (z := (Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)
      hH hcont hleg0dom (‖p - B‖) (|(Δ : ℝ)| / 8)
      (if |κ| ≤ K * |(Δ : ℝ)| then -(|(Δ : ℝ)| * ‖w - p‖ / 32)
       else |(Δ : ℝ)| + |κ| + |κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)))
      (|(Δ : ℝ)| / 32) M' (norm_nonneg _) hM'nn
      (fun τ hτ => by
        exact (hexpleg0 τ hτ).trans (le_of_eq (by ring)))
      hwt0 (div_pos hDa (by norm_num)) (div_nonneg hA0 (by norm_num))
      (by nlinarith [hA0])
  rw [h16] at hb0
  have hb1 := far_leg_bound (Φ := fun ζ => (Δ : ℂ) * (ζ + γ * L ζ) + (κ : ℂ) * L ζ)
      (f := f) (H := Hl) (Ω := G.domain upper q R)
      (z := (Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)
      hH hcont hleg1dom (0 : ℝ) (|(Δ : ℝ)| / 8)
      (if |κ| ≤ K * |(Δ : ℝ)| then -(|(Δ : ℝ)| * ‖w - p‖ / 32)
       else |(Δ : ℝ)| + |κ| + |κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)))
      (|(Δ : ℝ)| / 32) M' (le_refl _) hM'nn
      (fun τ hτ => by
        exact (hexpleg1 τ hτ).trans (le_of_eq (by ring)))
      hwt1 (div_pos hDa (by norm_num)) (div_nonneg hA0 (by norm_num))
      (by nlinarith [hA0])
  rw [h16] at hb1
  have hbf := far_leg_bound (Φ := fun ζ => (Δ : ℂ) * (ζ + γ * L ζ) + (κ : ℂ) * L ζ)
      (f := f) (H := Hl) (Ω := G.domain upper q R)
      (z := (Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)
      hH hcont hsegfardom (0 : ℝ) (|(Δ : ℝ)| / 16)
      (if |κ| ≤ K * |(Δ : ℝ)| then (0 : ℝ)
       else |(Δ : ℝ)| + |κ| + |κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)))
      (|(Δ : ℝ)| / 32) M' (le_refl _) hM'nn
      (fun τ hτ => by
        exact (hexplegfar τ hτ).trans (le_of_eq (by ring)))
      hwtfar (div_pos hDa (by norm_num)) (div_nonneg hA0 (by norm_num))
      (by nlinarith [hA0])
  rw [h32f] at hbf
  -- the triangle inequality over the three legs
  have htri : ‖Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl w - Hl v)‖ ≤
      ‖Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl w - Hl p)‖ +
      (‖Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl p - Hl B)‖ + ‖Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl B - Hl v)‖) := by
    have hsplit : Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl w - Hl v) =
        Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl w - Hl p) +
          (Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl p - Hl B) + Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl B - Hl v)) := by
      ring
    rw [hsplit]
    have h1 := norm_add_le (Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl w - Hl p))
      (Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl p - Hl B) + Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl B - Hl v))
    have h2 := norm_add_le (Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl p - Hl B)) (Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl B - Hl v))
    linarith [h1, h2]
  -- the primitive recovers the solution
  have hkey1 : Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * Complex.exp ((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w) = 1 := by
    have h0 : -((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w) + ((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w) = 0 := by ring
    rw [← Complex.exp_add, h0, Complex.exp_zero]
  have htweq : Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * Hl w = t w := by
    rw [hHldef]
    show Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Complex.exp ((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w) * t w) = t w
    calc Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Complex.exp ((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w) * t w)
        = (Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * Complex.exp ((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * t w := by ring
      _ = 1 * t w := by rw [hkey1]
      _ = t w := one_mul (t w)
  have hfinal : ‖t w‖ = ‖Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl w - Hl v)‖ := by
    have h1 : Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl w - Hl v) = Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * Hl w := by
      rw [hHv, sub_zero]
    rw [h1, htweq]
  by_cases hcase : |κ| ≤ K * |(Δ : ℝ)|
  · -- the ratio case: the three increments add up to the constant
    have hifpos : |κ| ≤ K * |(Δ : ℝ)| := hcase
    rw [if_pos hifpos] at hb0 hb1 hbf
    rw [if_pos hifpos]
    rw [Real.exp_zero, mul_one] at hbf
    have he : Real.exp (-(|(Δ : ℝ)| * ‖w - p‖ / 32)) ≤ Real.exp (0 : ℝ) := by
      have h1 : (0 : ℝ) ≤ |(Δ : ℝ)| * ‖w - p‖ / 32 :=
        div_nonneg (mul_nonneg hA0 (norm_nonneg _)) (by norm_num)
      exact Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_zero] at he
    have hM16 : (0 : ℝ) ≤ M' * (16 / |(Δ : ℝ)|) :=
      mul_nonneg hM'nn (div_nonneg (by norm_num) hA0)
    have hb0' : ‖Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl B - Hl v)‖ ≤ M' * (16 / |(Δ : ℝ)|) := by
      calc ‖Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl B - Hl v)‖
          ≤ M' * (16 / |(Δ : ℝ)|) * Real.exp (-(|(Δ : ℝ)| * ‖w - p‖ / 32)) := hb0
        _ ≤ M' * (16 / |(Δ : ℝ)|) * 1 := mul_le_mul_of_nonneg_left he hM16
        _ = M' * (16 / |(Δ : ℝ)|) := mul_one _
    have hb1' : ‖Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl p - Hl B)‖ ≤ M' * (16 / |(Δ : ℝ)|) := by
      calc ‖Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl p - Hl B)‖
          ≤ M' * (16 / |(Δ : ℝ)|) * Real.exp (-(|(Δ : ℝ)| * ‖w - p‖ / 32)) := hb1
        _ ≤ M' * (16 / |(Δ : ℝ)|) * 1 := mul_le_mul_of_nonneg_left he hM16
        _ = M' * (16 / |(Δ : ℝ)|) := mul_one _
    rw [hM'def] at hb0' hb1' hbf
    rw [hfinal]
    calc ‖Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl w - Hl v)‖
        ≤ ‖Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl w - Hl p)‖ +
            (‖Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl p - Hl B)‖ + ‖Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl B - Hl v)‖) := htri
      _ ≤ M * Real.exp (rate / 8) * residualWeight G upper q R lamL lamR w *
            (32 / |(Δ : ℝ)|) +
          (M * Real.exp (rate / 8) * residualWeight G upper q R lamL lamR w *
            (16 / |(Δ : ℝ)|) +
          M * Real.exp (rate / 8) * residualWeight G upper q R lamL lamR w *
            (16 / |(Δ : ℝ)|)) :=
            add_le_add hbf (add_le_add hb1' hb0')
      _ = Real.exp (rate / 8) * (64 / |(Δ : ℝ)|) * M *
            residualWeight G upper q R lamL lamR w := by ring
  · -- the general case: the exponents factor through the constant
    have hifneg : ¬(|κ| ≤ K * |(Δ : ℝ)|) := hcase
    rw [if_neg hifneg] at hb0 hb1 hbf
    rw [if_neg hifneg]
    have hEsplit : Real.exp (|(Δ : ℝ)| + |κ| + |κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) =
        Real.exp (|(Δ : ℝ)| + |κ|) * Real.exp (|κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) := by
      rw [← Real.exp_add]
    rw [hEsplit] at hb0 hb1 hbf
    have hprod1 : (0 : ℝ) ≤ 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith [abs_nonneg κ]))
        (by linarith [one_div_pos.mpr hDa])
    have hc'1 : (1 : ℝ) ≤ 1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|) := by
      have h1 : (0 : ℝ) ≤ 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|) := hprod1
      linarith
    have hc'pos : (0 : ℝ) < 1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|) := by linarith
    have hexp2 : Real.exp ((|κ| + 2) * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) =
        Real.exp (|κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) * ((1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) * (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) := by
      have h1 : Real.exp (2 * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) = (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) * (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) := by
        rw [show (2 : ℝ) * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) = Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) + Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) from by ring,
          Real.exp_add, Real.exp_log hc'pos]
      rw [show (|κ| + 2) * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) =
          |κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) + 2 * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) from by ring,
        Real.exp_add, h1]
    rw [hexp2]
    rw [hM'def] at hb0 hb1 hbf
    have hcomb : ‖t w‖ ≤ (64 * M * Real.exp (rate / 8) *
        residualWeight G upper q R lamL lamR w * Real.exp (|(Δ : ℝ)| + |κ|)) *
        ((1 / |(Δ : ℝ)|) * Real.exp (|κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)))) := by
      rw [hfinal]
      calc ‖Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl w - Hl v)‖
          ≤ ‖Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl w - Hl p)‖ +
              (‖Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl p - Hl B)‖ + ‖Complex.exp (-((Δ : ℂ) * (w + γ * L w) + (κ : ℂ) * L w)) * (Hl B - Hl v)‖) := htri
        _ ≤ M * Real.exp (rate / 8) * residualWeight G upper q R lamL lamR w *
              (32 / |(Δ : ℝ)|) * (Real.exp (|(Δ : ℝ)| + |κ|) *
                Real.exp (|κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)))) +
            (M * Real.exp (rate / 8) * residualWeight G upper q R lamL lamR w *
              (16 / |(Δ : ℝ)|) * (Real.exp (|(Δ : ℝ)| + |κ|) *
                Real.exp (|κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)))) +
            M * Real.exp (rate / 8) * residualWeight G upper q R lamL lamR w *
              (16 / |(Δ : ℝ)|) * (Real.exp (|(Δ : ℝ)| + |κ|) *
                Real.exp (|κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))))) :=
              add_le_add hbf (add_le_add hb1 hb0)
        _ = (64 * M * Real.exp (rate / 8) * residualWeight G upper q R lamL lamR w *
              Real.exp (|(Δ : ℝ)| + |κ|)) *
            ((1 / |(Δ : ℝ)|) * Real.exp (|κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)))) := by ring
    apply le_trans hcomb
    have hAX : (0 : ℝ) ≤ Real.exp (|κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) := (Real.exp_pos _).le
    have hstep1 : (1 / |(Δ : ℝ)|) * Real.exp (|κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) ≤
        (1 + |(Δ : ℝ)| + 1 / |(Δ : ℝ)|) * Real.exp (|κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) := by
      nlinarith [hAX, hD1]
    have hstep2 : (1 + |(Δ : ℝ)| + 1 / |(Δ : ℝ)|) * Real.exp (|κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) ≤
        (1 + |(Δ : ℝ)| + 1 / |(Δ : ℝ)|) *
        (Real.exp (|κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) * ((1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) * (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)))) := by
      have hinv : (0 : ℝ) ≤ 1 / |(Δ : ℝ)| := one_div_nonneg.mpr hA0
      have hnn : (0 : ℝ) ≤ (1 + |(Δ : ℝ)| + 1 / |(Δ : ℝ)|) *
          Real.exp (|κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) := by
        nlinarith [hD1, hAX, hinv, hA0]
      have hCp : (0 : ℝ) ≤ (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) + 1 := by linarith
      have hc2 : (1 : ℝ) ≤ (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) * (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) := by nlinarith [hc'1, hCp]
      nlinarith [hnn, hAX, hc2]
    have hfin0 := hstep1.trans hstep2
    have hP : (0 : ℝ) ≤ 64 * M * Real.exp (rate / 8) *
        residualWeight G upper q R lamL lamR w * Real.exp (|(Δ : ℝ)| + |κ|) := by
      apply mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0)
        (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le
    calc (64 * M * Real.exp (rate / 8) * residualWeight G upper q R lamL lamR w *
        Real.exp (|(Δ : ℝ)| + |κ|)) * ((1 / |(Δ : ℝ)|) * Real.exp (|κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)))) ≤
        (64 * M * Real.exp (rate / 8) * residualWeight G upper q R lamL lamR w *
        Real.exp (|(Δ : ℝ)| + |κ|)) * ((1 + |(Δ : ℝ)| + 1 / |(Δ : ℝ)|) *
        (Real.exp (|κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) * ((1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) * (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))))) :=
          mul_le_mul_of_nonneg_left hfin0 hP
      _ = Real.exp (rate / 8) * (64 * (1 + |(Δ : ℝ)| + 1 / |(Δ : ℝ)|) *
          Real.exp (|(Δ : ℝ)| + |κ|) *
          (Real.exp (|κ| * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))) * ((1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)) * (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))))) * M *
          residualWeight G upper q R lamL lamR w := by ring

end Geometry

/-- The vertex weight is trivial at either vertex, and on the ball about one vertex it
grows at most to the exponential of the clock of the opposite vertex over sixteen. -/
private lemma far_weights (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R lamL lamR : ℝ) (hq : (1 : ℝ) < q) (hR : 4 * q < R)
    (hlamL : 0 ≤ lamL) (hlamR : 0 ≤ lamR) :
    residualWeight G upper q R lamL lamR (residualLeftVertex G R) = 1 ∧
    residualWeight G upper q R lamL lamR (residualRightVertex G R) = 1 ∧
    (∀ z ∈ Metric.ball (residualRightVertex G R) G.vertexRadius,
      residualWeight G upper q R lamL lamR z ≤ Real.exp (lamR / 16)) ∧
    (∀ z ∈ Metric.ball (residualLeftVertex G R) G.vertexRadius,
      residualWeight G upper q R lamL lamR z ≤ Real.exp (lamL / 16)) := by
  have hqpos : (0 : ℝ) < q := by linarith
  have hRpos : (0 : ℝ) < R := by linarith
  have hf9 : G.factor = 9 := hG.1
  have hvr : G.vertexRadius = 1 / 16 := hG.2.2.2.2.1
  have hFpos : (0 : ℝ) < G.factor * R := by rw [hf9]; nlinarith
  have hns : ∀ x y : ℂ, ‖x - y‖ = ‖y - x‖ := fun x y => by
    rw [show x - y = -(y - x) from by ring, norm_neg]
  have hnorm2 : ‖residualRightVertex G R - residualLeftVertex G R‖ = 2 * G.factor * R := by
    have hEq : ((G.factor * R : ℝ) : ℂ) - ((-(G.factor * R) : ℝ) : ℂ) =
        ((2 * G.factor * R : ℝ) : ℂ) := by
      push_cast
      ring
    show ‖((G.factor * R : ℝ) : ℂ) - ((-(G.factor * R) : ℝ) : ℂ)‖ = 2 * G.factor * R
    rw [hEq]
    have h2 : ‖((2 * G.factor * R : ℝ) : ℂ)‖ = 2 * G.factor * R := by
      rw [Complex.norm_real]
      exact abs_of_pos (show (0 : ℝ) < 2 * G.factor * R by nlinarith [hFpos])
    rw [h2]
  have hvreL : (residualLeftVertex G R).re = -(G.factor * R) := by
    show ((-(G.factor * R) : ℝ) : ℂ).re = -(G.factor * R)
    exact Complex.ofReal_re _
  have hvreR : (residualRightVertex G R).re = G.factor * R := by
    show ((G.factor * R : ℝ) : ℂ).re = G.factor * R
    exact Complex.ofReal_re _
  have hvnpolyL : residualLeftVertex G R ∉
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
    intro hmem
    simp only [additivePolygon, Set.mem_ofPred_eq] at hmem
    have h1 : -G.factor * R < (residualLeftVertex G R).re := hmem.1
    rw [hvreL] at h1
    linarith
  have hvnpolyR : residualRightVertex G R ∉
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
    intro hmem
    simp only [additivePolygon, Set.mem_ofPred_eq] at hmem
    have h1 : (residualRightVertex G R).re < G.factor * R := hmem.2.1
    rw [hvreR] at h1
    linarith
  have hexLv : residualLeftExcess G upper q R (residualLeftVertex G R) = 0 := by
    unfold residualLeftExcess
    rw [if_pos ⟨Metric.mem_ball_self G.vertexRadius_positive, hvnpolyL⟩, sub_self, norm_zero]
  have hexRv : residualRightExcess G upper q R (residualRightVertex G R) = 0 := by
    unfold residualRightExcess
    rw [if_pos ⟨Metric.mem_ball_self G.vertexRadius_positive, hvnpolyR⟩, sub_self, norm_zero]
  have hvnballR : residualLeftVertex G R ∉
      Metric.ball (residualRightVertex G R) G.vertexRadius := by
    intro hball
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, hnorm2, hvr, hf9] at hball
    nlinarith [hR, hqpos]
  have hvnballL : residualRightVertex G R ∉
      Metric.ball (residualLeftVertex G R) G.vertexRadius := by
    intro hball
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, hns, hnorm2, hvr, hf9] at hball
    nlinarith [hR, hqpos]
  have hexRatL : residualRightExcess G upper q R (residualLeftVertex G R) = 0 := by
    unfold residualRightExcess
    rw [if_neg (fun h => hvnballR h.1)]
  have hexLatR : residualLeftExcess G upper q R (residualRightVertex G R) = 0 := by
    unfold residualLeftExcess
    rw [if_neg (fun h => hvnballL h.1)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold residualWeight
    rw [hexLv, hexRatL, mul_zero, mul_zero, add_zero, Real.exp_zero]
  · unfold residualWeight
    rw [hexRv, hexLatR, mul_zero, mul_zero, add_zero, Real.exp_zero]
  · intro z hz
    rw [Metric.mem_ball, dist_eq_norm, hvr] at hz
    have hnear : z ∉ Metric.ball (residualLeftVertex G R) G.vertexRadius := by
      intro hb
      rw [Metric.mem_ball, dist_eq_norm, hvr] at hb
      have htr : ‖residualRightVertex G R - residualLeftVertex G R‖ ≤
          ‖z - residualRightVertex G R‖ + ‖z - residualLeftVertex G R‖ := by
        have hdist := dist_triangle (residualRightVertex G R) z (residualLeftVertex G R)
        rw [dist_comm (residualRightVertex G R) z] at hdist
        simp only [dist_eq_norm] at hdist
        exact hdist
      rw [hnorm2, hf9] at htr
      nlinarith [htr, hz, hb, hR, hqpos]
    have hexLz : residualLeftExcess G upper q R z = 0 := by
      unfold residualLeftExcess
      rw [if_neg (fun h => hnear h.1)]
    have hrex : residualRightExcess G upper q R z ≤ 1 / 16 := by
      have h1 : residualRightExcess G upper q R z ≤
          ‖z - residualRightVertex G R‖ := by
        unfold residualRightExcess
        split <;> first
          | exact le_rfl
          | exact norm_nonneg _
      linarith
    unfold residualWeight
    rw [hexLz, mul_zero, zero_add]
    have hlam0 : lamR * residualRightExcess G upper q R z ≤ lamR * (1 / 16) :=
      mul_le_mul_of_nonneg_left hrex hlamR
    exact (Real.exp_le_exp.mpr hlam0).trans
      (le_of_eq (by rw [show lamR * (1 / 16) = lamR / 16 from by ring]))
  · intro z hz
    rw [Metric.mem_ball, dist_eq_norm, hvr] at hz
    have hnear : z ∉ Metric.ball (residualRightVertex G R) G.vertexRadius := by
      intro hb
      rw [Metric.mem_ball, dist_eq_norm, hvr] at hb
      have htr : ‖residualRightVertex G R - residualLeftVertex G R‖ ≤
          ‖z - residualRightVertex G R‖ + ‖z - residualLeftVertex G R‖ := by
        have hdist := dist_triangle (residualRightVertex G R) z (residualLeftVertex G R)
        rw [dist_comm (residualRightVertex G R) z] at hdist
        simp only [dist_eq_norm] at hdist
        exact hdist
      rw [hnorm2, hf9] at htr
      nlinarith [htr, hz, hb, hR, hqpos]
    have hexRz : residualRightExcess G upper q R z = 0 := by
      unfold residualRightExcess
      rw [if_neg (fun h => hnear h.1)]
    have hrex : residualLeftExcess G upper q R z ≤ 1 / 16 := by
      have h1 : residualLeftExcess G upper q R z ≤
          ‖z - residualLeftVertex G R‖ := by
        unfold residualLeftExcess
        split <;> first
          | exact le_rfl
          | exact norm_nonneg _
      linarith
    unfold residualWeight
    rw [hexRz, mul_zero, add_zero]
    have hlam0 : lamL * residualLeftExcess G upper q R z ≤ lamL * (1 / 16) :=
      mul_le_mul_of_nonneg_left hrex hlamL
    exact (Real.exp_le_exp.mpr hlam0).trans
      (le_of_eq (by rw [show lamL * (1 / 16) = lamL / 16 from by ring]))

/-- On the ball about the far vertex, outside the lateral polygon, the residual kernel is bounded.
For `|κ| ≤ K |Δ|` the bound is a constant times `exp (lam / 8) / |Δ|`, with the damping of the side of `Δ`. -/
theorem residual_kernel_far (K : ℝ) (hK : 0 ≤ K) : ∃ C₀ θ₀ : ℝ, 0 < C₀ ∧ 1 < θ₀ ∧
    ∃ J : ℤ → ℝ → ℝ → ℝ → ℝ, ∀ (Δ : ℤ) (κ lamL lamR : ℝ), Δ ≠ 0 → 0 ≤ lamL → 0 ≤ lamR →
      0 ≤ J Δ κ lamL lamR ∧
      (|κ| ≤ K * |(Δ : ℝ)| →
        J Δ κ lamL lamR ≤ C₀ * Real.exp ((if 0 < Δ then lamR else lamL) / 8) / |(Δ : ℝ)|) ∧
      ∀ θ₁, θ₀ ≤ θ₁ → ∀ G : AdditiveLateralGeometry, StandardGeometry G → θ₁ ≤ G.threshold →
        ResidualKernelBoundOn G θ₁ Δ κ lamL lamR (J Δ κ lamL lamR)
          (fun upper q R => {w | w ∈ Metric.ball (residualFarVertex G R Δ) G.vertexRadius ∧
            w ∉ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper}) := by
  refine ⟨64, 8192 * (1 + K) + 2, by norm_num, by nlinarith [hK], ?_⟩
  refine ⟨fun Δ κ lamL lamR => Real.exp ((if 0 < Δ then lamR else lamL) / 8) *
      (if |κ| ≤ K * |(Δ : ℝ)| then 64 / |(Δ : ℝ)|
       else 64 * (1 + |(Δ : ℝ)| + 1 / |(Δ : ℝ)|) * Real.exp (|(Δ : ℝ)| + |κ|) *
         Real.exp ((|κ| + 2) * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)))), ?_⟩
  intro Δ κ lamL lamR hΔ hlamL hlamR
  have hDa : (0 : ℝ) < |(Δ : ℝ)| := by
    have hc : ((Δ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hΔ
    exact abs_pos.mpr hc
  refine ⟨?_, ?_, ?_⟩
  · show (0 : ℝ) ≤ Real.exp ((if 0 < Δ then lamR else lamL) / 8) *
      (if |κ| ≤ K * |(Δ : ℝ)| then 64 / |(Δ : ℝ)|
       else 64 * (1 + |(Δ : ℝ)| + 1 / |(Δ : ℝ)|) * Real.exp (|(Δ : ℝ)| + |κ|) *
         Real.exp ((|κ| + 2) * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|))))
    by_cases hr : |κ| ≤ K * |(Δ : ℝ)|
    · rw [if_pos hr]
      exact mul_nonneg (Real.exp_pos _).le (div_nonneg (by norm_num) hDa.le)
    · rw [if_neg hr]
      have hinn : (0 : ℝ) ≤ 1 + |(Δ : ℝ)| + 1 / |(Δ : ℝ)| := by
        have h1 : (0 : ℝ) ≤ 1 / |(Δ : ℝ)| := one_div_nonneg.mpr hDa.le
        linarith
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hinn)
          (Real.exp_pos _).le) (Real.exp_pos _).le)
  · intro hratio
    show Real.exp ((if 0 < Δ then lamR else lamL) / 8) *
      (if |κ| ≤ K * |(Δ : ℝ)| then 64 / |(Δ : ℝ)|
       else 64 * (1 + |(Δ : ℝ)| + 1 / |(Δ : ℝ)|) * Real.exp (|(Δ : ℝ)| + |κ|) *
         Real.exp ((|κ| + 2) * Real.log (1 + 32768 * (|κ| + 1) * (1 + 1 / |(Δ : ℝ)|)))) ≤
      64 * Real.exp ((if 0 < Δ then lamR else lamL) / 8) / |(Δ : ℝ)|
    rw [if_pos hratio]
    exact le_of_eq (by field_simp [hDa.ne'])
  · intro θ₁ hθ₁ G hG hthr upper q R hq hR γ hγq t f M hfcont hfM ht ht0 w hwdom hwregion
    obtain ⟨hwball0, hwpoly⟩ := hwregion
    have hq1 : (1 : ℝ) < q := G.threshold_large.trans hq
    have hqbig : 8192 * (1 + K) + 2 ≤ q := by linarith [hθ₁, hthr, hq]
    have hgn : ‖γ‖ ≤ q / 8192 := by
      have hθge : (8192 : ℝ) ≤ 8192 * (1 + K) + 2 := by nlinarith [hK]
      have hγ8 : ‖γ‖ * 8192 ≤ q := by nlinarith [hγq, norm_nonneg γ, hθge]
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 8192)).mpr hγ8
    have hfarw := far_weights G hG upper q R lamL lamR hq1 hR hlamL hlamR
    by_cases hpos : 0 < Δ
    · -- the left vertex decays, the far ball sits at the right vertex
      have hDpos : (0 : ℝ) < ((Δ : ℤ) : ℝ) := by exact_mod_cast hpos
      have hstart : residualStartVertex G R Δ = residualLeftVertex G R := by
        unfold residualStartVertex
        rw [if_pos hpos]
      have hfarv : residualFarVertex G R Δ = residualRightVertex G R := by
        unfold residualFarVertex
        rw [if_pos hpos]
      rw [hfarv] at hwball0
      have hvcL : (((-1 * (G.factor * R) : ℝ) : ℂ)) = residualLeftVertex G R := by
        simp only [residualLeftVertex]
        congr 1
        ring
      have hcent : -((((-1 * (G.factor * R) : ℝ) : ℂ))) = residualRightVertex G R := by
        simp only [residualRightVertex]
        have h2 : (-1 : ℝ) * (G.factor * R) * (-1) = G.factor * R := by ring
        have hkey : (((-1 * (G.factor * R) : ℝ) : ℂ)) * (-1) =
            ((G.factor * R : ℝ) : ℂ) := by
          exact_mod_cast h2
        rw [show (-((((-1 * (G.factor * R) : ℝ) : ℂ)))) =
            (((-1 * (G.factor * R) : ℝ) : ℂ)) * (-1) from by ring, hkey]
      rw [← hcent] at hwball0
      have hmain := far_kernel_assembly K Δ hΔ κ lamL lamR
        (if 0 < Δ then lamR else lamL) hlamL hlamR G hG upper q R (-1) hq hR (Or.inl rfl)
        (by rw [abs_of_pos hDpos]; ring)
        (by rw [hvcL]; exact hfarw.1)
        rfl
        (by rw [hstart, hvcL])
        (by rw [if_pos hpos]; exact hlamR) hqbig
        (fun z hz => by
          rw [hcent] at hz
          rw [show (if 0 < Δ then lamR else lamL) = lamR from if_pos hpos]
          exact hfarw.2.2.1 z hz)
        γ hgn t f M hfcont hfM ht ht0 w hwdom hwball0 hwpoly
      exact hmain
    · -- the right vertex decays, the far ball sits at the left vertex
      have hDle : ((Δ : ℤ) : ℝ) ≤ 0 := by
        exact_mod_cast (show Δ ≤ 0 by omega)
      have hstart : residualStartVertex G R Δ = residualRightVertex G R := by
        unfold residualStartVertex
        rw [if_neg hpos]
      have hfarv : residualFarVertex G R Δ = residualLeftVertex G R := by
        unfold residualFarVertex
        rw [if_neg hpos]
      rw [hfarv] at hwball0
      have hvcR : ((((1 : ℝ) * (G.factor * R) : ℝ) : ℂ)) = residualRightVertex G R := by
        simp only [residualRightVertex]
        congr 1
        ring
      have hcent : -(((((1 : ℝ) * (G.factor * R) : ℝ) : ℂ))) = residualLeftVertex G R := by
        simp only [residualLeftVertex]
        have h2 : (1 : ℝ) * (G.factor * R) * (-1) = -(G.factor * R) := by ring
        have hkey : ((((1 : ℝ) * (G.factor * R) : ℝ) : ℂ)) * (-1) =
            ((-(G.factor * R) : ℝ) : ℂ) := by
          exact_mod_cast h2
        rw [show (-(((((1 : ℝ) * (G.factor * R) : ℝ) : ℂ)))) =
            ((((1 : ℝ) * (G.factor * R) : ℝ) : ℂ)) * (-1) from by ring, hkey]
      rw [← hcent] at hwball0
      have hmain := far_kernel_assembly K Δ hΔ κ lamL lamR
        (if 0 < Δ then lamR else lamL) hlamL hlamR G hG upper q R 1 hq hR (Or.inr rfl)
        (by rw [abs_of_nonpos hDle]; ring)
        (by rw [hvcR]; exact hfarw.2.1)
        rfl
        (by rw [hstart, hvcR])
        (by rw [if_neg hpos]; exact hlamL) hqbig
        (fun z hz => by
          rw [hcent] at hz
          rw [show (if 0 < Δ then lamR else lamL) = lamL from if_neg hpos]
          exact hfarw.2.2.2 z hz)
        γ hgn t f M hfcont hfM ht ht0 w hwdom hwball0 hwpoly
      exact hmain
end Hilbert16.AdditiveB
