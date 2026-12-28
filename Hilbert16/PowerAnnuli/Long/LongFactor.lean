import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
/-!
# The factor of a long power passage

On a long passage of annulus data with time power one, write the state as
`u = u_L e^y` with `u_L` the state at the left end. The coefficient
`A T u^{m-1} = (A T u_L^{m-1}) e^{(m-1) y}` and the profiles
`χ_j T^{a_j} u^{β_j} = (χ_j T^{a_j} u_L^{β_j}) e^{β_j y}` split into
pure-time monomials and a state factor. Profiles with `a_j = 0` are constant
in time; their constants `c_j = χ_j u_L^{β_j}` join the ordinary block. The
state factor is
`g(O, c, X, y) = e^{(m-1) y} F(O, (X + c) ⊙ e^{β y}, 0)`,
a bounded analytic field on the part of its argument space where the state
is bounded and the factor arguments lie in the factor domain.
Source: 10-terminal.tex:76-95, 160-194, 430-468.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Metric

variable {r k : ℕ}

section Proj

variable (r k)

/-- The ordinary block of the long factor arguments. -/
def lfO (w : ComplexSpace (k + r + r + 1)) : ComplexSpace k := fun l =>
  w (Fin.castAdd 1 (Fin.castAdd r (Fin.castAdd r l)))

/-- The time-constant profile constants. -/
def lfC (w : ComplexSpace (k + r + r + 1)) : ComplexSpace r := fun j =>
  w (Fin.castAdd 1 (Fin.castAdd r (Fin.natAdd k j)))

/-- The time-dependent profile monomials. -/
def lfX (w : ComplexSpace (k + r + r + 1)) : ComplexSpace r := fun j =>
  w (Fin.castAdd 1 (Fin.natAdd (k + r) j))

/-- The normalized logarithmic state. -/
def lfZ (w : ComplexSpace (k + r + r + 1)) : ℂ := w (Fin.natAdd (k + r + r) 0)

end Proj

/-- The factor arguments of the long factor. -/
def lfArgs (β : Fin r → ℝ) (w : ComplexSpace (k + r + r + 1)) : ComplexSpace (k + r + 1) :=
  Fin.append (Fin.append (lfO r k w)
    (fun j => (lfX r k w j + lfC r k w j) * Complex.exp ((β j : ℂ) * lfZ r k w)))
    (fun _ : Fin 1 => (0 : ℂ))

theorem lfCoord_analytic (i : Fin (k + r + r + 1)) (w : ComplexSpace (k + r + r + 1)) :
    AnalyticAt ℂ (fun w : ComplexSpace (k + r + r + 1) => w i) w :=
  (ContinuousLinearMap.proj i : ComplexSpace (k + r + r + 1) →L[ℂ] ℂ).analyticAt w

theorem lfZ_analytic (w : ComplexSpace (k + r + r + 1)) :
    AnalyticAt ℂ (lfZ r k) w := lfCoord_analytic _ w

theorem lfArgs_analytic (β : Fin r → ℝ) (w : ComplexSpace (k + r + r + 1)) :
    AnalyticAt ℂ (lfArgs β) w := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp only [lfArgs, Fin.append_left, lfO]; exact lfCoord_analytic _ _
    · simp only [lfArgs, Fin.append_left, Fin.append_right, lfX, lfC]
      exact ((lfCoord_analytic _ _).add (lfCoord_analytic _ _)).mul
        (analyticAt_cexp.comp (analyticAt_const.mul (lfZ_analytic w)))
  · simp only [lfArgs, Fin.append_right]; exact analyticAt_const

theorem norm_cexp_mul_le (e : ℝ) (z : ℂ) : ‖Complex.exp ((e : ℂ) * z)‖ ≤ Real.exp (|e| * ‖z‖) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have h1 : ((e : ℂ) * z).re = e * z.re := by simp
  rw [h1]
  calc e * z.re ≤ |e * z.re| := le_abs_self _
    _ = |e| * |z.re| := abs_mul _ _
    _ ≤ |e| * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (abs_nonneg _)

/-- The long factor `e^{e z} F(O, (X + c) ⊙ e^{β z}, 0)` on states `‖z‖ < Z`. -/
def longFactor (F : BoundedAnalyticField (k + r + 1)) (e : ℝ) (β : Fin r → ℝ) (Z : ℝ) :
    BoundedAnalyticField (k + r + r + 1) where
  domain := {w | ‖lfZ r k w‖ < Z} ∩ lfArgs β ⁻¹' F.domain
  domain_open := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_lt (continuous_iff_continuousAt.mpr fun w =>
        (lfZ_analytic w).continuousAt).norm continuous_const
    · exact F.domain_open.preimage
        (continuous_iff_continuousAt.mpr fun w => (lfArgs_analytic β w).continuousAt)
  value := fun w => Complex.exp ((e : ℂ) * lfZ r k w) * F.value (lfArgs β w)
  analytic := by
    intro w hw
    exact (analyticAt_cexp.comp (analyticAt_const.mul (lfZ_analytic w))).mul
      (AnalyticAt.comp (g := F.value) (f := lfArgs β) (F.analytic _ hw.2) (lfArgs_analytic β w))
  bound := Real.exp (|e| * Z) * F.bound
  bound_positive := mul_pos (Real.exp_pos _) F.bound_positive
  bounded := by
    intro w hw
    rw [norm_mul]
    have h1 : ‖Complex.exp ((e : ℂ) * lfZ r k w)‖ ≤ Real.exp (|e| * Z) :=
      (norm_cexp_mul_le e _).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hw.1.le (abs_nonneg _)))
    exact mul_le_mul h1 (F.bounded _ hw.2) (norm_nonneg _) (Real.exp_pos _).le
  real_values := by
    intro x hx
    have hreal : ∀ y : ComplexSpace (k + r + 1), (∀ j, (y j).im = 0) →
        (fun j => ((y j).re : ℂ)) = y := by
      intro y hy
      funext j
      exact Complex.ext (by simp) (by simp [hy j])
    have hA : ∀ j, (lfArgs β (fun j => (x j : ℂ)) j).im = 0 := by
      intro j
      refine Fin.addCases (fun m => ?_) (fun m => ?_) j
      · refine Fin.addCases (fun l => ?_) (fun i => ?_) m
        · simp [lfArgs, lfO]
        · simp only [lfArgs, Fin.append_left, Fin.append_right, lfX, lfC, lfZ]
          rw [← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
            ← Complex.ofReal_mul, Complex.ofReal_im]
      · simp [lfArgs]
    have hv : (F.value (lfArgs β (fun j => (x j : ℂ)))).im = 0 := by
      have h := F.real_values (fun j => (lfArgs β (fun j => (x j : ℂ)) j).re)
        (by rw [hreal _ hA]; exact hx.2)
      rwa [hreal _ hA] at h
    have he : (Complex.exp ((e : ℂ) * lfZ r k (fun j => (x j : ℂ)))).im = 0 := by
      simp only [lfZ]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_im]
    simp only [Complex.mul_im, hv, he, mul_zero, zero_mul, add_zero]

/-- The real long factor at real arguments. -/
theorem longFactor_realValue (F : BoundedAnalyticField (k + r + 1)) (e : ℝ) (β : Fin r → ℝ)
    (Z : ℝ) (O : Space k) (c X : Space r) (y : ℝ) :
    (longFactor F e β Z).realValue
      (Fin.append (Fin.append (Fin.append O c) X) (fun _ : Fin 1 => y)) =
      Real.exp (e * y) * F.realValue (Fin.append (Fin.append O
        (fun j => (X j + c j) * Real.exp (β j * y))) (fun _ : Fin 1 => (0 : ℝ))) := by
  have hargs : lfArgs β (fun j => ((Fin.append (Fin.append (Fin.append O c) X)
      (fun _ : Fin 1 => y) j : ℝ) : ℂ)) = fun j => ((Fin.append (Fin.append O
        (fun j => (X j + c j) * Real.exp (β j * y))) (fun _ : Fin 1 => (0 : ℝ)) j : ℝ) : ℂ) := by
    funext j
    refine Fin.addCases (fun m => ?_) (fun m => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun i => ?_) m
      · simp [lfArgs, lfO]
      · simp only [lfArgs, Fin.append_left, Fin.append_right, lfX, lfC, lfZ]
        push_cast
        ring_nf
    · simp [lfArgs]
  have hz : lfZ r k (fun j => ((Fin.append (Fin.append (Fin.append O c) X)
      (fun _ : Fin 1 => y) j : ℝ) : ℂ)) = (y : ℂ) := by
    simp [lfZ]
  show (Complex.exp ((e : ℂ) * lfZ r k _) * F.value (lfArgs β _)).re = _
  rw [hargs, hz, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
  rfl

#print axioms longFactor
#print axioms longFactor_realValue

end Hilbert16.PowerAnnuli
