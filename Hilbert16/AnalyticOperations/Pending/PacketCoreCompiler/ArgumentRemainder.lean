import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompactTaylor
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawTaylorRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
/-! # The analytic remainder as a function of its actual arguments -/

noncomputable section

namespace Hilbert16.AnalyticOperations.ArgumentTaylor

open Hilbert16.Blueprint Set Metric
open scoped BigOperators

variable {s : ℕ}

/-- The base tuple in the first half of the argument coordinates. -/
def base (z : ComplexSpace (s + s)) : ComplexSpace s :=
  fun i => z (Fin.castAdd s i)

/-- The increment in the second half of the argument coordinates. -/
def increment (z : ComplexSpace (s + s)) : ComplexSpace s :=
  fun i => z (Fin.natAdd s i)

/-- The finite colored Taylor polynomial, with its original slot order. -/
def polynomial (N : ℕ) (f : ComplexSpace s → ℂ) (y v : ComplexSpace s) : ℂ :=
  ∑ p ∈ Finset.range N, (1 / (p.factorial : ℂ)) *
    ∑ color : Fin p → Fin s, analyticCoordinateJet (List.ofFn color) f y *
      ∏ q : Fin p, v (color q)

/-- The actual difference of the operation and its finite Taylor polynomial. -/
def remainder (N : ℕ) (f : ComplexSpace s → ℂ) (z : ComplexSpace (s + s)) : ℂ :=
  f (base z + increment z) - polynomial N f (base z) (increment z)

/-- Coordinate projection cannot increase distance between argument pairs. -/
theorem dist_base_le (z w : ComplexSpace (s + s)) : dist (base z) (base w) ≤ dist z w := by
  simp only [dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    norm_le_pi_norm (z - w) (Fin.castAdd s i)

/-- The increment projection also retains the pair's distance bound. -/
theorem dist_increment_le (z w : ComplexSpace (s + s)) :
    dist (increment z) (increment w) ≤ dist z w := by
  simp only [dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    norm_le_pi_norm (z - w) (Fin.natAdd s i)

/-- The exact remainder is holomorphic wherever both actual endpoints are
admitted by the operation's argument domain. -/
theorem analyticAt_remainder {f : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)}
    (hf : AnalyticOnNhd ℂ f U) (N : ℕ) (z : ComplexSpace (s + s))
    (hy : base z ∈ U) (hyv : base z + increment z ∈ U) :
    AnalyticAt ℂ (remainder N f) z := by
  have hb : AnalyticAt ℂ (base (s := s)) z :=
    AnalyticAt.pi fun i =>
      (ContinuousLinearMap.proj (Fin.castAdd s i) : ComplexSpace (s + s) →L[ℂ] ℂ).analyticAt z
  have hv : AnalyticAt ℂ (increment (s := s)) z :=
    AnalyticAt.pi fun i =>
      (ContinuousLinearMap.proj (Fin.natAdd s i) : ComplexSpace (s + s) →L[ℂ] ℂ).analyticAt z
  apply AnalyticAt.sub
  · exact (hf _ hyv).comp (f := fun w => base w + increment w) (hb.add hv)
  · unfold polynomial
    apply Finset.analyticAt_fun_sum
    intro p _
    apply AnalyticAt.mul analyticAt_const
    apply Finset.analyticAt_fun_sum
    intro color _
    apply AnalyticAt.mul
    · exact (analyticCoordinateJet_on (List.ofFn color) hf _ hy).comp hb
    · apply Finset.analyticAt_fun_prod
      intro q _
      exact (ContinuousLinearMap.proj (Fin.natAdd s (color q)) :
        ComplexSpace (s + s) →L[ℂ] ℂ).analyticAt z

/-- A pair ball changes each endpoint by at most twice its radius. -/
theorem endpoints_mem_closedBall {z₀ : ComplexSpace s} {z w : ComplexSpace (s + s)}
    {δ a : ℝ} (hroom : dist (base z) z₀ + ‖increment z‖ + 2 * a ≤ δ)
    (ha : 0 ≤ a) (hw : w ∈ ball z a) :
    base w ∈ closedBall z₀ δ ∧ base w + increment w ∈ closedBall z₀ δ := by
  have hdist : dist w z < a := mem_ball.mp hw
  have hb : dist (base w) (base z) ≤ dist w z := dist_base_le w z
  have hv : dist (increment w) (increment z) ≤ dist w z := dist_increment_le w z
  have hb₀ := dist_triangle (base w) (base z) z₀
  have hv₀ : ‖increment w‖ ≤ dist (increment w) (increment z) + ‖increment z‖ := by
    simpa only [dist_zero_right] using dist_triangle (increment w) (increment z) 0
  have hsum : dist (base w + increment w) z₀ ≤ dist (base w) z₀ + ‖increment w‖ := by
    simpa only [dist_eq_norm, sub_add_eq_add_sub] using norm_add_le (base w - z₀) (increment w)
  constructor <;> apply mem_closedBall.mpr
  · have hn := norm_nonneg (increment z)
    linarith
  · linarith

/-- The uniform value bound holds on the actual pair ball, including
when the central increment is zero. -/
theorem norm_remainder_on_ball {f : ComplexSpace s → ℂ} {z₀ : ComplexSpace s}
    {z : ComplexSpace (s + s)} {δ a M : ℝ} (N : ℕ) (hN : 0 < N)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ δ))
    (hM : ∀ y ∈ closedBall z₀ δ, ‖iteratedFDeriv ℂ N f y‖ ≤ M)
    (hM₀ : 0 ≤ M) (ha : 0 ≤ a)
    (hroom : dist (base z) z₀ + ‖increment z‖ + 2 * a ≤ δ)
    {w : ComplexSpace (s + s)} (hw : w ∈ ball z a) :
    ‖remainder N f w‖ ≤ M * (‖increment z‖ + a) ^ N / ((N - 1).factorial : ℝ) := by
  obtain ⟨hy, hyv⟩ := endpoints_mem_closedBall hroom ha hw
  have hinc : ‖increment w‖ ≤ ‖increment z‖ + a := by
    have := dist_triangle (increment w) (increment z) 0
    have hp := dist_increment_le w z
    have hd := mem_ball.mp hw
    simp only [dist_zero_right] at this
    linarith
  exact (analytic_colored_taylor_on_closedBall N hN hf hM hy hyv).trans (by
    gcongr)

end Hilbert16.AnalyticOperations.ArgumentTaylor
