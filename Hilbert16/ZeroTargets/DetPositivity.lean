import Hilbert16.Blueprint.FlagGeometry
/-
Zero subtrees: determination scales are positive on the real ray.

Mathematical names only. On the real ray the determination logarithm has
vanishing imaginary part by the angular estimate, so the determination
scale is a positive real exponential. In particular its real part is
nonnegative: the sign input of the growth transfer. Source:
03-separation.tex:321–433.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Determination scales are positive reals on the real ray. -/
theorem detScale_pos_on_ray {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j i : Fin m)
    (hji : j ≤ i) (z : ℂ) (hr : z ∈ (G.room sign j).domain) (him : z.im = 0) :
    0 < (((G.determination sign j).scale i z).re) := by
  have him0 : ((G.determination sign j).logarithm i z).im = 0 := by
    have h := G.angular_imaginary sign j i z hji hr
    rw [him] at h
    simp only [mul_zero, zero_mul, sub_zero, abs_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  have hlog : (G.determination sign j).logarithm i z
      = (((((G.determination sign j).logarithm i z).re : ℝ)) : ℂ) := by
    apply Complex.ext
    · rfl
    · rw [him0]
      rfl
  have hscale : (G.determination sign j).scale i z
      = Complex.exp (((((G.determination sign j).logarithm i z).re : ℝ)) : ℂ) :=
    congrArg Complex.exp hlog
  rw [hscale, ← Complex.ofReal_exp, Complex.ofReal_re]
  exact Real.exp_pos _

#print axioms detScale_pos_on_ray

/-- Determination logarithms are real on the real ray. -/
theorem detScale_im_eq_zero_on_ray {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j i : Fin m)
    (hji : j ≤ i) (z : ℂ) (hr : z ∈ (G.room sign j).domain) (him : z.im = 0) :
    ((G.determination sign j).logarithm i z).im = 0 := by
  have h := G.angular_imaginary sign j i z hji hr
  rw [him] at h
  simp only [mul_zero, zero_mul, sub_zero, abs_zero] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

#print axioms detScale_im_eq_zero_on_ray

/-- Determination scale real parts are norms on the real ray. -/
theorem detScale_re_eq_norm_on_ray {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j i : Fin m)
    (hji : j ≤ i) (z : ℂ) (hr : z ∈ (G.room sign j).domain) (him : z.im = 0) :
    (((G.determination sign j).scale i z).re)
      = ‖(G.determination sign j).scale i z‖ := by
  have him0 := detScale_im_eq_zero_on_ray G sign j i hji z hr him
  have hlog : (G.determination sign j).logarithm i z
      = (((((G.determination sign j).logarithm i z).re : ℝ)) : ℂ) := by
    apply Complex.ext
    · rfl
    · rw [him0]
      rfl
  have hscale : (G.determination sign j).scale i z
      = Complex.exp (((((G.determination sign j).logarithm i z).re : ℝ)) : ℂ) :=
    congrArg Complex.exp hlog
  rw [hscale, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.norm_real]
  exact (abs_of_nonneg (Real.exp_pos _).le).symm

#print axioms detScale_re_eq_norm_on_ray

end Hilbert16.ZeroTargets
