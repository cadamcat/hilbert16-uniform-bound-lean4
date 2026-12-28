import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.AnalyticBallRealDerivatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.Blueprint.Controls
/-! # Derivative estimates for the actual analytic Taylor remainder -/

noncomputable section

namespace Hilbert16.AnalyticOperations.ArgumentTaylor

open Hilbert16.Blueprint Set Metric

variable {s : ℕ} {f : ComplexSpace s → ℂ} {z₀ : ComplexSpace s}
  {z : ComplexSpace (s + s)} {δ a M : ℝ}

/-- Cauchy's estimate on an actual pair ball bounds the real multilinear
derivatives before any independent input map is substituted. The ball
radius remains positive even when the central increment is zero. -/
theorem norm_iteratedFDeriv_remainder_radius (N r : ℕ) (hN : 0 < N)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ δ))
    (hM : ∀ y ∈ closedBall z₀ δ, ‖iteratedFDeriv ℂ N f y‖ ≤ M)
    (hM₀ : 0 ≤ M) (ha : 0 < a)
    (hroom : dist (base z) z₀ + ‖increment z‖ + 2 * a ≤ δ) :
    ‖iteratedFDeriv ℝ r (remainder N f) z‖ ≤
      (M * (‖increment z‖ + a) ^ N / ((N - 1).factorial : ℝ)) *
        (2 / (a / ((r : ℝ) + 1))) ^ r := by
  have hε : 0 < a / ((r : ℝ) + 1) := by positivity
  have hana : AnalyticOnNhd ℂ (remainder N f) (ball z a) := by
    intro w hw
    obtain ⟨hy, hyv⟩ := endpoints_mem_closedBall hroom ha.le hw
    exact analyticAt_remainder hf N w hy hyv
  have hb : ∀ w ∈ ball z a,
      ‖remainder N f w‖ ≤ M * (‖increment z‖ + a) ^ N / ((N - 1).factorial : ℝ) :=
    fun _ hw => norm_remainder_on_ball N hN hf hM hM₀ ha.le hroom hw
  have hcenter : z ∈ ball z (a - (r : ℝ) * (a / ((r : ℝ) + 1))) := by
    apply mem_ball_self
    have heq : a - (r : ℝ) * (a / ((r : ℝ) + 1)) = a / ((r : ℝ) + 1) := by
      field_simp [(by positivity : (r : ℝ) + 1 ≠ 0)]
      <;> ring
    rw [heq]
    exact hε
  exact Hilbert16.AdditiveA.real_iteratedFDeriv_bound_of_analytic_ball
    (by positivity) hε hana hb r hcenter

/-- With increments at most the positive pair radius, each argument
derivative loses only its order from the Taylor power. -/
theorem norm_iteratedFDeriv_remainder_scaled (N r : ℕ) (hN : 0 < N) (hr : r ≤ N)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ δ))
    (hM : ∀ y ∈ closedBall z₀ δ, ‖iteratedFDeriv ℂ N f y‖ ≤ M)
    (hM₀ : 0 ≤ M) (ha : 0 < a) (hinc : ‖increment z‖ ≤ a)
    (hroom : dist (base z) z₀ + 3 * a ≤ δ) :
    ‖iteratedFDeriv ℝ r (remainder N f) z‖ ≤
      (M * 2 ^ N * (2 * ((r : ℝ) + 1)) ^ r / ((N - 1).factorial : ℝ)) *
        a ^ (N - r) := by
  have hroom' : dist (base z) z₀ + ‖increment z‖ + 2 * a ≤ δ := by linarith
  calc
    _ ≤ (M * (‖increment z‖ + a) ^ N / ((N - 1).factorial : ℝ)) *
        (2 / (a / ((r : ℝ) + 1))) ^ r :=
      norm_iteratedFDeriv_remainder_radius N r hN hf hM hM₀ ha hroom'
    _ ≤ (M * (2 * a) ^ N / ((N - 1).factorial : ℝ)) *
        (2 / (a / ((r : ℝ) + 1))) ^ r := by gcongr; linarith
    _ = _ := by
      have hquot : 2 / (a / ((r : ℝ) + 1)) = (2 * ((r : ℝ) + 1)) / a := by
        field_simp [ha.ne', (by positivity : (r : ℝ) + 1 ≠ 0)]
        <;> ring
      have hpow : a ^ N = a ^ (N - r) * a ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hr]
      rw [hquot, mul_pow, div_pow, hpow]
      field_simp [ha.ne', (by positivity : ((N - 1).factorial : ℝ) ≠ 0)]
      <;> ring

end Hilbert16.AnalyticOperations.ArgumentTaylor
