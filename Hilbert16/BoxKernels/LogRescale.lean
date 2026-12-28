import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.LogSegment
/-!
# Shorter terminal logarithm of a normalized passage

The affine clock from `u` to `v` visits the intermediate logarithm
`u + θ (v − u)` at normalized time `θ`. Replacing the terminal logarithm
by that intermediate value reproduces the original profile at time `θ s`.
A solution of the normalized scalar ODE therefore restricts, after the
linear change of time `s ↦ θ s`, to a solution whose log-length is `θ`
times the original increment.
Source: 10-terminal.tex:160–173.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

theorem logSegment_scale (u v θ s : ℝ) :
    logSegment u (u + θ * (v - u)) s = logSegment u v (θ * s) := by
  simp only [logSegment]
  ring

theorem logSegmentProfile_scale {r : ℕ} (exponent : Fin r → ℝ) (c : Space r)
    (u v θ s : ℝ) :
    logSegmentProfile exponent c u (u + θ * (v - u)) s =
      logSegmentProfile exponent c u v (θ * s) := by
  funext j
  simp [logSegmentProfile, logSegment_scale]

/-- A normalized solution, read on the subinterval of relative length `θ`,
solves the same scalar ODE with terminal logarithm `u + θ (v − u)`. -/
theorem hasDerivAt_rescaled_log_segment {r : ℕ} (Z : ℝ → ℝ) (amplitude Δ : ℝ)
    (factor : Space r → ℝ → ℝ) (exponent : Fin r → ℝ) (c : Space r)
    (u v θ s : ℝ)
    (hZ : HasDerivAt Z
      (amplitude * Δ *
        factor (logSegmentProfile exponent c u v (θ * s)) (Z (θ * s)))
      (θ * s)) :
    HasDerivAt (fun t => Z (θ * t))
      (amplitude * (θ * Δ) *
        factor (logSegmentProfile exponent c u (u + θ * (v - u)) s)
          (Z (θ * s)))
      s := by
  have hscale : HasDerivAt (fun t : ℝ => θ * t) θ s := by
    simpa using (hasDerivAt_id s).const_mul θ
  have hcomp := hZ.comp s hscale
  rw [Function.comp_def] at hcomp
  have hprof := logSegmentProfile_scale exponent c u v θ s
  rw [← hprof] at hcomp
  have hcoeff :
      (amplitude * Δ *
          factor (logSegmentProfile exponent c u (u + θ * (v - u)) s)
            (Z (θ * s))) * θ =
        amplitude * (θ * Δ) *
          factor (logSegmentProfile exponent c u (u + θ * (v - u)) s)
            (Z (θ * s)) := by
    ring
  rw [hcoeff] at hcomp
  exact hcomp

theorem hasDerivAt_rescaled_log_segment_on {r : ℕ} (Z : ℝ → ℝ) (amplitude Δ : ℝ)
    (factor : Space r → ℝ → ℝ) (exponent : Fin r → ℝ) (c : Space r)
    (u v θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hZ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Z
      (amplitude * Δ *
        factor (logSegmentProfile exponent c u v t) (Z t)) t)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => Z (θ * t))
      (amplitude * (θ * Δ) *
        factor (logSegmentProfile exponent c u (u + θ * (v - u)) s)
          (Z (θ * s)))
      s := by
  have hmem : θ * s ∈ Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg hθ.1 hs.1, ?_⟩
    calc
      θ * s ≤ θ * 1 := mul_le_mul_of_nonneg_left hs.2 hθ.1
      _ = θ := mul_one θ
      _ ≤ 1 := hθ.2
  exact hasDerivAt_rescaled_log_segment Z amplitude Δ factor exponent c u v θ s
    (hZ (θ * s) hmem)

#print axioms logSegment_scale
#print axioms logSegmentProfile_scale
#print axioms hasDerivAt_rescaled_log_segment
#print axioms hasDerivAt_rescaled_log_segment_on

end Hilbert16.BoxKernels
