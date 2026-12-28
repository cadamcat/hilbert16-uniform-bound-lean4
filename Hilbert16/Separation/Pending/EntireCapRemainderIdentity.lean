import Hilbert16.Separation.EntireCapDefs
/-!
The exact remainder of the entire cap after its linear terms in relative
input perturbations `x (1 + a)`, `y (1 + b)`. With `r = x / y`, the input
weights are `A = x e^{-r}` and `S = y (1 - (1 + r) e^{-r})`, and the remainder
is `-y (1 + b) e^{-r} (e^{-r δ} - 1 + r δ)` with `δ = (a - b) / (1 + b)`.
Source: 02-flags.tex:305–320, 426–447; 03-separation.tex:959–977.
-/

namespace Hilbert16.Separation

/- Proof sketch.
`x (1 + a) / (y (1 + b)) = r (1 + δ)` with `δ = (a - b) / (1 + b)` (uses `y ≠ 0`,
`1 + b ≠ 0`), so `exp (-(x (1 + a) / (y (1 + b)))) = exp (-r) * exp (-(r δ))`
(`Complex.exp_add`, `Complex.ofReal_exp`). Then both sides are polynomial in
`exp (-r)`, `exp (-(r δ))`, `a`, `b`: unfold `entireCappedGap`, push casts,
`field_simp` and `ring` (note `r δ (1 + b) = r (a - b)` and `y r = x`). -/
/-- The entire cap minus its value and linear terms in relative perturbations.
Source: 02-flags.tex:305–320, 426–447; 03-separation.tex:959–977. -/
theorem entireCappedGap_perturbed_remainder {x y : ℝ} {a b : ℂ} (hy : 0 < y)
    (hb : 1 + b ≠ 0) :
    let r : ℝ := x / y
    entireCappedGap ((x : ℂ) * (1 + a)) ((y : ℂ) * (1 + b)) -
        (((y * (1 - Real.exp (-r)) : ℝ) : ℂ) + ((x * Real.exp (-r) : ℝ) : ℂ) * a +
          ((y * (1 - (1 + r) * Real.exp (-r)) : ℝ) : ℂ) * b) =
      -((y : ℂ) * (1 + b) * ((Real.exp (-r) : ℝ) : ℂ) *
        (Complex.exp (-((r : ℂ) * ((a - b) / (1 + b)))) - 1 +
          (r : ℂ) * ((a - b) / (1 + b)))) := by
  dsimp only
  set r : ℝ := x / y with hr
  set d : ℂ := (a - b) / (1 + b) with hd
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hxy : (x : ℂ) = (r : ℂ) * (y : ℂ) := by
    rw [hr]
    push_cast
    field_simp
  have hd1 : d * (1 + b) = a - b := by
    rw [hd]
    field_simp
  have hquot : (x : ℂ) * (1 + a) / ((y : ℂ) * (1 + b)) = (r : ℂ) * (1 + d) := by
    rw [hxy, hd]
    field_simp
    ring
  have harg : -((x : ℂ) * (1 + a) / ((y : ℂ) * (1 + b))) =
      ((-r : ℝ) : ℂ) + (-((r : ℂ) * d)) := by
    rw [hquot]
    push_cast
    ring
  have hexp : Complex.exp (-((x : ℂ) * (1 + a) / ((y : ℂ) * (1 + b)))) =
      ((Real.exp (-r) : ℝ) : ℂ) * Complex.exp (-((r : ℂ) * d)) := by
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp]
  simp only [entireCappedGap]
  rw [hexp]
  push_cast
  rw [hxy]
  have ha : a = (a - b) + b := by ring
  rw [ha, ← hd1]
  ring

end Hilbert16.Separation
