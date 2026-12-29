import Hilbert16.Blueprint.FlagGeometry
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Hilbert16.Separation.FreeScaleTaylor
import Hilbert16.Separation.UncappedFreeTube
import Hilbert16.Separation.FreeGapPaths
import Hilbert16.Separation.EntireCapDefs
/-!
The entire cap's complex exponential inputs in relative form: the free gap
`x₀ e^{z - anchor}` is its real value times `1 + a`, `a = e^{i Im z} - 1`, and
the tuned child exponential is its real value times `1 + b`, `b` the child's
relative increment. The tuning cancels from `b`.
Source: 02-flags.tex:305–320; 03-separation.tex:959–977.
-/

namespace Hilbert16.Separation

open Hilbert16.Blueprint

/- Proof sketch.
Copy `capped_free_inputs_relative` (CappedFreeIdentity.lean:111): its two
argument identities `hx` (via `z - anchor = (z.re - anchor) + i z.im`,
`Complex.exp_add`) and `hy` (division by the nonzero real scale) do not use
`cappedGap`; rewrite both arguments of `entireCappedGap` with them. -/
/-- Relative form of the entire cap's inputs at a complex point.
Source: 02-flags.tex:305–320; 03-separation.tex:959–977. -/
theorem entire_capped_free_inputs_relative {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (child : Fin k) (x₀ η : ℝ) (z : ℂ) :
    let x := exponentialGap x₀ P.anchor z.re
    let y := η * P.scale (F.freeNode child) z.re
    let a := Complex.exp (Complex.I * (z.im : ℂ)) - 1
    let b := Complex.exp (P.freeLog z child) / ((P.scale (F.freeNode child) z.re : ℝ) : ℂ) - 1
    entireCappedGap ((x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ)))
        ((η : ℂ) * Complex.exp (P.freeLog z child)) =
      entireCappedGap ((x : ℂ) * (1 + a)) ((y : ℂ) * (1 + b)) := by
  dsimp only
  have hexponent : z - (P.anchor : ℂ) =
      ((z.re - P.anchor : ℝ) : ℂ) + Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp
  have hx : (x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ)) =
      ((exponentialGap x₀ P.anchor z.re : ℝ) : ℂ) *
        (1 + (Complex.exp (Complex.I * (z.im : ℂ)) - 1)) := by
    rw [hexponent, Complex.exp_add, ← Complex.ofReal_exp]
    dsimp only [exponentialGap]
    push_cast
    ring
  have hscale : ((P.scale (F.freeNode child) z.re : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos (P.referenceLog (F.freeNode child) z.re)).ne'
  have hy : (η : ℂ) * Complex.exp (P.freeLog z child) =
      ((η * P.scale (F.freeNode child) z.re : ℝ) : ℂ) *
        (1 + (Complex.exp (P.freeLog z child) / ((P.scale (F.freeNode child) z.re : ℝ) : ℂ) - 1)) := by
    push_cast
    field_simp [hscale]
    ring
  exact congrArg₂ entireCappedGap hx hy

end Hilbert16.Separation
