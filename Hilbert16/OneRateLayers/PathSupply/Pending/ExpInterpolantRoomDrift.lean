import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantDeriv
/-! # Vertical drift of Gaussian aimed families -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A Gaussian interpolant is complex differentiable at every point of `ℂ`. -/
private theorem expInterpolant_differentiableAt {n : ℕ} (b x : Space n) (δ a : ℝ) (z : ℂ) :
    DifferentiableAt ℂ (expInterpolant b x δ a) z := by
  refine differentiableAt_pi.mpr fun j => ?_
  simp only [expInterpolant]
  fun_prop

/-- Every point of a segment from a real point `r` to `z` has imaginary part at most `|z.im|`
in absolute value, so the segment stays in the unit strip when `z` does. -/
private theorem expInterpolant_segment_im_lt_one {r : ℝ} {z w : ℂ} (hz : |z.im| < 1)
    (hw : w ∈ segment ℝ (r : ℂ) z) : |w.im| < 1 := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hw
  have hq1 : q ≤ 1 := by linarith
  have him : (p • (r : ℂ) + q • z).im = q * z.im := by
    simp [Complex.add_im]
  rw [him, abs_mul, abs_of_nonneg hq]
  calc q * |z.im| ≤ 1 * |z.im| := mul_le_mul_of_nonneg_right hq1 (abs_nonneg _)
    _ = |z.im| := one_mul _
    _ < 1 := hz

/-- At a real point the Gaussian interpolant takes real values equal to the Gaussian reference
`b j + (x j - b j) * exp (-(δ (r - a))²)`. -/
private theorem expInterpolant_ofReal {n : ℕ} (b x : Space n) (δ a r : ℝ) :
    expInterpolant b x δ a (r : ℂ) =
      fun j => ((b j + (x j - b j) * Real.exp (-(δ * (r - a)) ^ 2) : ℝ) : ℂ) := by
  funext j
  simp only [expInterpolant]
  push_cast
  ring

/- Proof sketch. Put `M₁ := max 0 M₀` and take `C := M₁ * Real.exp (D₀ ^ 2) * (D₀ + 2 * D₀ ^ 2)`.
Fix `i sign j z` in the room with `|z.im| ≤ 1`; write `x := z.re`. The room lies in the ordinary
domain (`(test i).full_ordinary_range sign j z hz`), so `|z.im| < 1` (`hdomain i`). Let
`g := expInterpolant b (x i) (δ i) (a i)`, an entire function (`Complex.exp`, polynomial in `z`),
equal to the ordinary value (`hval i`). Every point `w` of `segment ℝ (x : ℂ) z` has
`|w.im| ≤ |z.im| < 1`, so `‖deriv g w‖ ≤ C` (`expInterpolant_deriv_le` with `M₁`, since
`|x i j - b j| ≤ M₁`), and the mean value inequality (`Convex.norm_image_sub_le_of_norm_deriv_le`,
`convex_segment`) gives `‖g z - g x‖ ≤ C * ‖z - x‖ = C * |z.im|`. Finally `g x` is the real
reference at `x` (`hreference i`, `expInterpolant`, `Complex.ofReal_exp`, `Complex.ofReal_pow`).
source: 04-calculus.tex:49–52,780–783; 03-separation.tex:91–98 (the Gaussian interpolants).
constants: C = max 0 M₀ · exp (D₀²) · (D₀ + 2 D₀²). -/
/-- A family of Gaussian interpolants with real references given by the same formula, bounded
offsets and rates, and ordinary domains inside the unit strip, has a vertical drift constant on its
rooms.
Source: 04-calculus.tex:49–52,780–783. -/
theorem OrdinaryRoomDrift.of_expInterpolant {R : PacketRequest m n k b} {ι : Type}
    (test : ι → PacketTest F n b R) (x : ι → Space n) (δ a : ι → ℝ) (D₀ M₀ : ℝ)
    (hδ : ∀ i, 0 ≤ δ i) (hδD : ∀ i, δ i ≤ D₀) (hx : ∀ i j, |x i j - b j| ≤ M₀)
    (hdomain : ∀ i, (test i).ordinary.domain ⊆ {z : ℂ | |z.im| < 1})
    (hval : ∀ i, (test i).ordinary.value = expInterpolant b (x i) (δ i) (a i))
    (hreference : ∀ i, (test i).ordinary.real_reference =
      fun u j => b j + (x i j - b j) * Real.exp (-(δ i * (u - a i)) ^ 2)) :
    OrdinaryRoomDrift test := by
  unfold OrdinaryRoomDrift
  refine ⟨max 0 M₀ * Real.exp (D₀ ^ 2) * (D₀ + 2 * D₀ ^ 2), ?_⟩
  intro i sign j z hz hf _
  have hstrip : |z.im| < 1 := hdomain i ((test i).full_ordinary_range sign j z hz hf).1
  have hM₁ : 0 ≤ max 0 M₀ := le_max_left _ _
  have hx₁ : ∀ l, |x i l - b l| ≤ max 0 M₀ := fun l => (hx i l).trans (le_max_right _ _)
  have hderiv : ∀ w ∈ segment ℝ (z.re : ℂ) z,
      ‖deriv (expInterpolant b (x i) (δ i) (a i)) w‖ ≤
        max 0 M₀ * Real.exp (D₀ ^ 2) * (D₀ + 2 * D₀ ^ 2) := fun w hw =>
    expInterpolant_deriv_le b (x i) (δ i) (a i) D₀ (max 0 M₀) (hδ i) (hδD i) hM₁ hx₁ w
      (expInterpolant_segment_im_lt_one hstrip hw)
  have hmvt : ‖expInterpolant b (x i) (δ i) (a i) z -
      expInterpolant b (x i) (δ i) (a i) (z.re : ℂ)‖ ≤
        max 0 M₀ * Real.exp (D₀ ^ 2) * (D₀ + 2 * D₀ ^ 2) * ‖z - (z.re : ℂ)‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w _ => expInterpolant_differentiableAt b (x i) (δ i) (a i) w) hderiv
      (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hnorm : ‖z - (z.re : ℂ)‖ = |z.im| := by
    have hsub : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have href : (fun l => ((test i).ordinary.real_reference z.re l : ℂ)) =
      expInterpolant b (x i) (δ i) (a i) (z.re : ℂ) := by
    rw [hreference i, expInterpolant_ofReal]
  rw [hval i, href, ← hnorm]
  exact hmvt

end Hilbert16.OneRateLayers.PathSupply
