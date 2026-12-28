import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Hilbert16.Blueprint.FlagGeometry
/-!
A holomorphic controlled determination logarithm has complex derivative
close to the real angular speed.
Source: 02-flags.tex:355–360, 389–404, 636–697.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/- Proof sketch. Write `L' := deriv L z`. By `hL.fderiv_restrictScalars ℝ`,
`fderiv ℝ L z Complex.I = Complex.I * L'`. The real part and imaginary part of `L`
are `Complex.reCLM ∘ L` and `Complex.imCLM ∘ L`, so
`fderiv ℝ (fun w => (L w).im) z Complex.I = (Complex.I * L').im = L'.re` and
`fderiv ℝ (fun w => (L w).re) z Complex.I = (Complex.I * L').re = -L'.im`.
`geometry.angular_speed` gives `|L'.re - rate| ≤ e * rate`, and
`geometry.vertical_real_speed` gives `|L'.im| ≤ e * rate`; conclude with
`Complex.norm_le_abs_re_add_abs_im` (or `abs_re_add_abs_im`). -/
/-- The complex derivative of a holomorphic determination logarithm is the
angular speed up to twice the angular error.
Source: 02-flags.tex:355–360, 389–404, 636–697. -/
theorem norm_deriv_logarithm_sub_rate_le (geometry : AngularGeometry P)
    {sign : Bool} {j l : Fin m} {z : ℂ} (hjl : j ≤ l)
    (hz : z ∈ (geometry.room sign j).domain)
    (hL : DifferentiableAt ℂ ((geometry.determination sign j).logarithm l) z) :
    ‖deriv ((geometry.determination sign j).logarithm l) z - (P.rate l z.re : ℂ)‖ ≤
      2 * geometry.error.value z.re * P.rate l z.re := by
  let L := (geometry.determination sign j).logarithm l
  have him : fderiv ℝ (fun w => (L w).im) z Complex.I = (deriv L z).re := by
    change fderiv ℝ (Complex.imCLM ∘ L) z Complex.I = (deriv L z).re
    rw [fderiv_comp (𝕜 := ℝ) z Complex.imCLM.differentiableAt (hL.restrictScalars ℝ)]
    rw [hL.fderiv_restrictScalars ℝ]
    simp [L]
  have hre : fderiv ℝ (fun w => (L w).re) z Complex.I = -(deriv L z).im := by
    change fderiv ℝ (Complex.reCLM ∘ L) z Complex.I = -(deriv L z).im
    rw [fderiv_comp (𝕜 := ℝ) z Complex.reCLM.differentiableAt (hL.restrictScalars ℝ)]
    rw [hL.fderiv_restrictScalars ℝ]
    simp [L]
  have hspeed := geometry.angular_speed sign j l z hjl hz
  have hvertical := geometry.vertical_real_speed sign j l z hjl hz
  rw [him] at hspeed
  rw [hre] at hvertical
  have hvertical' : |(deriv L z).im| ≤ geometry.error.value z.re * P.rate l z.re := by
    simpa only [abs_neg] using hvertical
  calc
    ‖deriv L z - (P.rate l z.re : ℂ)‖
        ≤ |(deriv L z - (P.rate l z.re : ℂ)).re| +
            |(deriv L z - (P.rate l z.re : ℂ)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
    _ = |(deriv L z).re - P.rate l z.re| + |(deriv L z).im| := by simp
    _ ≤ geometry.error.value z.re * P.rate l z.re +
          geometry.error.value z.re * P.rate l z.re := add_le_add hspeed hvertical'
    _ = 2 * geometry.error.value z.re * P.rate l z.re := by ring

end Hilbert16.Separation
