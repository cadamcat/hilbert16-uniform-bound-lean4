import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.PacketTests
/-! # Entire corrections with a prescribed vertical jet

An entire function which is real on the real line, vanishes to a high order at a real point `u`, decays along the
real line, and has prescribed value, first and second derivative along the vertical line through `u` at a height
`v ≠ 0`. It is a Gaussian times a power of `z - u` times a polynomial with real coefficients in `(z - u) / v`; the
coefficients are found by a triangular solve at the point `y = i`, where `1 + y²` vanishes. They are of the size of
the prescribed jet divided by the value of the Gaussian factor there.
Source: `04-calculus.tex:695–786` (interpolation with corrections of high degree at a complex point). -/

noncomputable section

namespace Hilbert16.CleanRoom

open Complex Hilbert16.Blueprint

/-- Iterated real derivatives of an entire function along the real line are its complex derivatives. -/
theorem iteratedDeriv_ofReal_of_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F) (a : ℕ) :
    iteratedDeriv a (fun t : ℝ => F t) = fun t : ℝ => iteratedDeriv a F (t : ℂ) := by
  induction a with
  | zero => funext t; simp
  | succ a ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hd : Differentiable ℂ (iteratedDeriv a F) := ContDiff.differentiable_iteratedDeriv' a hF.contDiff
    rw [iteratedDeriv_succ]
    exact ((hd t).hasDerivAt.comp_ofReal).deriv

namespace JetCorrector

end JetCorrector

namespace JetCorrector

end JetCorrector

/-- A function with a zero of order `p` at `u` has vanishing derivatives of order below `p` there. -/
theorem iteratedDeriv_pow_mul_eq_zero (u : ℂ) : ∀ (e p : ℕ) (H : ℂ → ℂ), Differentiable ℂ H → e < p →
    iteratedDeriv e (fun z => (z - u) ^ p * H z) u = 0 := by
  intro e
  induction e with
  | zero =>
    intro p H _ lt
    simp [zero_pow (Nat.pos_iff_ne_zero.mp lt)]
  | succ e ih =>
    intro p H hH lt
    obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have d : deriv (fun z => (z - u) ^ (p + 1) * H z) =
        fun z => (z - u) ^ p * (((p + 1 : ℕ) : ℂ) * H z + (z - u) * deriv H z) := by
      funext z
      have w : HasDerivAt (fun z : ℂ => (z - u) ^ (p + 1)) (((p + 1 : ℕ) : ℂ) * (z - u) ^ p) z := by
        have h := (hasDerivAt_pow (p + 1) (z - u)).comp z ((hasDerivAt_id z).sub_const u)
        simpa only [Function.comp_def, id, mul_one, Nat.add_sub_cancel] using h
      have m : HasDerivAt (fun z => (z - u) ^ (p + 1) * H z)
          (((p + 1 : ℕ) : ℂ) * (z - u) ^ p * H z + (z - u) ^ (p + 1) * deriv H z) z :=
        w.mul (hH z).hasDerivAt
      rw [m.deriv]
      ring
    rw [iteratedDeriv_succ', d]
    exact ih p _ (((differentiable_const _).mul hH).add
      ((differentiable_id.sub_const u).mul hH.deriv)) (by omega)

namespace JetCorrector

end JetCorrector

end Hilbert16.CleanRoom
