import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Real.Pi.Bounds
import Hilbert16.AdditiveA.Pending.LogLinear
/-!
# The endpoint value of the inverse action stays on the side of the determination

The inverse action `w` of an action value `A` solves `w + δ q log (w / q) = A`.
When `A` is well inside the half-plane of the lateral determination, `w` is
close to `A` and stays there. When `A` is nearly real, the inner clock `q` is
nearly real too (the action value does not turn back against it), and the
imaginary part of the equation `ζ + δ log ζ = Y` for `ζ = w / q`, `Y = A / q`
shows that `ζ` turns below the real ray at most by the cone angle and the
imaginary part of `δ`, whatever the size of the real part of `δ`. In both
cases `w` clears the obstacle line of the lateral polygon.

Source: `06-additive.tex:129–170,193–213`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

/-- The imaginary part measured towards the half-plane of a lateral
determination. -/
def sideIm (upper : Bool) (z : ℂ) : ℝ := if upper then z.im else -z.im

theorem sideIm_add (upper : Bool) (z w : ℂ) :
    sideIm upper (z + w) = sideIm upper z + sideIm upper w := by
  cases upper <;> simp [sideIm] <;> ring

theorem sideIm_sub (upper : Bool) (z w : ℂ) :
    sideIm upper (z - w) = sideIm upper z - sideIm upper w := by
  cases upper <;> simp [sideIm] <;> ring

theorem sideIm_mul (upper : Bool) (z w : ℂ) :
    sideIm upper (z * w) = z.re * sideIm upper w + sideIm upper z * w.re := by
  cases upper <;> simp [sideIm, Complex.mul_im] <;> ring

theorem sideIm_conj (upper : Bool) (z : ℂ) :
    sideIm upper (starRingEnd ℂ z) = -sideIm upper z := by
  cases upper <;> simp [sideIm]

theorem abs_sideIm (upper : Bool) (z : ℂ) : |sideIm upper z| = |z.im| := by
  cases upper <;> simp [sideIm]

theorem sideIm_ofReal_mul (upper : Bool) (r : ℝ) (z : ℂ) :
    sideIm upper ((r : ℂ) * z) = r * sideIm upper z := by
  cases upper <;> simp [sideIm]

end Hilbert16.AdditiveA
