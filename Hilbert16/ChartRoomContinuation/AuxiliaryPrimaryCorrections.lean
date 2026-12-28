import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationTarget
/-! # Uniqueness of the two remaining primary corrections -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.ImplicitRoots

/-- At the nonreal interpolation point the even and odd corrections contribute
independently to the real and imaginary parts. Source: `04-calculus.tex:731–739`. -/
theorem interpolation_primary_corrections_unique {n : ℕ} (u c₀ : ℝ) (r : ℕ)
    {c h : ℝ} (hc : 0 < c) (nonreal : h ≠ 0) (pole : |c * h| < Real.pi / 2)
    (ev od ev' od' : Space n)
    (agree : ∀ j,
      (ev j : ℂ) * interpolationBasis c c₀ u (interpolationEven r) ((u : ℂ) + Complex.I * h) +
        (od j : ℂ) * interpolationBasis c c₀ u (interpolationOdd r) ((u : ℂ) + Complex.I * h) =
      (ev' j : ℂ) * interpolationBasis c c₀ u (interpolationEven r) ((u : ℂ) + Complex.I * h) +
        (od' j : ℂ) * interpolationBasis c c₀ u (interpolationOdd r) ((u : ℂ) + Complex.I * h)) :
    ev = ev' ∧ od = od' := by
  have positive (d : ℕ) : 0 < (c * |h|) ^ d := pow_pos (mul_pos hc (abs_pos.mpr nonreal)) d
  have evenNe := abs_pos.mp ((positive _).trans_le (abs_evenDen_ge (c₀ := c₀) hc r pole))
  have oddNe := abs_pos.mp ((positive _).trans_le (abs_oddDen_ge (c₀ := c₀) hc r pole))
  have coordinates (j : Fin n) :
      ev j * evenDen c c₀ h r = ev' j * evenDen c c₀ h r ∧
        od j * oddDen c c₀ h r = od' j * oddDen c c₀ h r := by
    have shift : (u : ℂ) + Complex.I * h - u = Complex.I * h := by ring
    have eq := agree j
    simp only [interpolationBasis_eq, shift, basisC_even_I, basisC_odd_I] at eq
    exact ⟨by simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.re eq,
      by simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.im eq⟩
  exact ⟨funext fun j => mul_right_cancel₀ evenNe (coordinates j).1,
    funext fun j => mul_right_cancel₀ oddNe (coordinates j).2⟩

#print axioms interpolation_primary_corrections_unique

end Hilbert16.FramePolynomial.ChartRoomAssembly
