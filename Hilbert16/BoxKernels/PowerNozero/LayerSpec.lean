import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.ZeroBase
/-!
# One-rate layer specs of nozero boxes with nonzero time exponent

On a long passage of a nozero box with `λ ≠ 0`, in the oriented logarithmic
clock `θ = σ log τ`, every monomial (the coefficient `B τ^λ` and each profile
`b_j τ^{r_j}`) decays from one end: from the left when `σ` times its rate is
negative, from the right otherwise. Both charge lists contain all monomials
with weights `D |rate|`; a monomial carries its amplitude on its decaying side
and zero on the other. With rate `q = L/D` the normalized field is
`q · Dσ · M₀ · f(η, X, z)`, where `M₀` and `X` are the reassembled
monomials; it vanishes at zero layers, so the base flow is zero.
Source: 10-terminal.tex:179-194.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Metric

variable {r k : ℕ}

section Proj

variable (r k)

/-- Argument space of the box layer field: time, left and right amplitudes of
the `r + 1` monomials, state and ordinary block. -/
abbrev BLArg := ComplexSpace (1 + (r + 1) + (r + 1) + 1 + k)

def blE (w : BLArg r k) : ComplexSpace (r + 1) := fun i =>
  w (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd 1 i))))

def blH (w : BLArg r k) : ComplexSpace (r + 1) := fun i =>
  w (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd _ i)))

def blZ (w : BLArg r k) : ℂ := w (Fin.castAdd _ (Fin.natAdd _ (0 : Fin 1)))

def blEta (w : BLArg r k) : ComplexSpace k := fun l => w (Fin.natAdd _ l)

/-- Reassembled monomials. -/
def blM (w : BLArg r k) : ComplexSpace (r + 1) := fun i => blE r k w i + blH r k w i

/-- Factor arguments of a box layer argument. -/
def blArgs (w : BLArg r k) : ComplexSpace (k + r + 1) :=
  Fin.append (Fin.append (blEta r k w) (fun j => blM r k w j.succ)) (fun _ : Fin 1 => blZ r k w)

end Proj

theorem blCoord_analytic (j : Fin (1 + (r + 1) + (r + 1) + 1 + k)) (w : BLArg r k) :
    AnalyticAt ℂ (fun w : BLArg r k => w j) w :=
  (ContinuousLinearMap.proj j : BLArg r k →L[ℂ] ℂ).analyticAt w

theorem blArgs_analytic (w : BLArg r k) : AnalyticAt ℂ (blArgs r k) w := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp only [blArgs, Fin.append_left, blEta]; exact blCoord_analytic _ _
    · simp only [blArgs, Fin.append_left, Fin.append_right, blM, blE, blH]
      exact (blCoord_analytic _ _).add (blCoord_analytic _ _)
  · simp only [blArgs, Fin.append_right, blZ]; exact blCoord_analytic _ _

theorem blM0_analytic (w : BLArg r k) : AnalyticAt ℂ (fun w => blM r k w 0) w := by
  simp only [blM, blE, blH]
  exact (blCoord_analytic _ _).add (blCoord_analytic _ _)

/-- The box layer field `κ · M₀ · F(η, X, z)` on the part of the argument
space where `|M₀| < Amax` and the factor arguments lie in the factor domain. -/
def boxLayerField (F : BoundedAnalyticField (k + r + 1)) (κ : ℝ) (Amax : ℝ) (hA : 0 < Amax) :
    BoundedAnalyticField (1 + (r + 1) + (r + 1) + 1 + k) where
  domain := {w | ‖blM r k w 0‖ < Amax} ∩ blArgs r k ⁻¹' F.domain
  domain_open := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_lt (continuous_iff_continuousAt.mpr fun w =>
        (blM0_analytic w).continuousAt).norm continuous_const
    · exact F.domain_open.preimage
        (continuous_iff_continuousAt.mpr fun w => (blArgs_analytic w).continuousAt)
  value := fun w => (κ : ℂ) * blM r k w 0 * F.value (blArgs r k w)
  analytic := by
    intro w hw
    exact (analyticAt_const.mul (blM0_analytic w)).mul
      (AnalyticAt.comp (g := F.value) (f := blArgs r k) (F.analytic _ hw.2) (blArgs_analytic w))
  bound := |κ| * Amax * F.bound + 1
  bound_positive := by have := F.bound_positive; positivity
  bounded := by
    intro w hw
    obtain ⟨h0, h1⟩ := hw
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hF := F.bounded _ h1
    have : |κ| * ‖blM r k w 0‖ * ‖F.value (blArgs r k w)‖ ≤ |κ| * Amax * F.bound :=
      mul_le_mul (mul_le_mul_of_nonneg_left h0.le (abs_nonneg _)) hF (norm_nonneg _)
        (by positivity)
    linarith
  real_values := by
    intro x hx
    have hreal : ∀ y : ComplexSpace (k + r + 1), (∀ j, (y j).im = 0) →
        (fun j => ((y j).re : ℂ)) = y := by
      intro y hy
      funext j
      exact Complex.ext (by simp) (by simp [hy j])
    have hA : ∀ j, (blArgs r k (fun j => (x j : ℂ)) j).im = 0 := by
      intro j
      refine Fin.addCases (fun m => ?_) (fun m => ?_) j
      · refine Fin.addCases (fun l => ?_) (fun i => ?_) m
        · simp [blArgs, blEta]
        · simp [blArgs, blM, blE, blH]
      · simp [blArgs, blZ]
    have hv : (F.value (blArgs r k (fun j => (x j : ℂ)))).im = 0 := by
      have h := F.real_values (fun j => (blArgs r k (fun j => (x j : ℂ)) j).re)
        (by rw [hreal _ hA]; exact hx.2)
      rwa [hreal _ hA] at h
    have hM : (blM r k (fun j => (x j : ℂ)) 0).im = 0 := by simp [blM, blE, blH]
    simp only [Complex.mul_im, hv, hM, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_mul,
      add_zero]

theorem boxLayerField_zero_layers (F : BoundedAnalyticField (k + r + 1)) (κ Amax : ℝ)
    (hA : 0 < Amax) (t z : ℂ) (η : ComplexSpace k) :
    (boxLayerField F κ Amax hA).value (Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => t) (0 : ComplexSpace (r + 1))) (0 : ComplexSpace (r + 1)))
        (fun _ : Fin 1 => z)) η) = 0 := by
  show (κ : ℂ) * blM r k _ 0 * _ = 0
  have : blM r k (Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => t) (0 : ComplexSpace (r + 1))) (0 : ComplexSpace (r + 1)))
        (fun _ : Fin 1 => z)) η) 0 = 0 := by
    simp [blM, blE, blH]
  rw [this, mul_zero, zero_mul]

/-- Real values of the box layer field at real block arguments. -/
theorem boxLayerField_realValue (F : BoundedAnalyticField (k + r + 1)) (κ Amax : ℝ)
    (hA : 0 < Amax) (t : ℝ) (E H : Space (r + 1)) (z : ℝ) (η : Space k) :
    (boxLayerField F κ Amax hA).realValue (Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => t) E) H) (fun _ : Fin 1 => z)) η) =
      κ * (E 0 + H 0) * F.realValue (Fin.append (Fin.append η (fun j => E j.succ + H j.succ))
        (fun _ : Fin 1 => z)) := by
  have hargs : blArgs r k (fun j => ((Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => t) E) H) (fun _ : Fin 1 => z)) η j : ℝ) : ℂ)) =
      fun j => ((Fin.append (Fin.append η (fun j => E j.succ + H j.succ))
        (fun _ : Fin 1 => z) j : ℝ) : ℂ) := by
    funext j
    refine Fin.addCases (fun m => ?_) (fun m => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun i => ?_) m
      · simp [blArgs, blEta]
      · simp [blArgs, blM, blE, blH]
    · simp [blArgs, blZ]
  have hM : blM r k (fun j => ((Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => t) E) H) (fun _ : Fin 1 => z)) η j : ℝ) : ℂ)) 0 =
      ((E 0 + H 0 : ℝ) : ℂ) := by
    simp [blM, blE, blH]
  show ((κ : ℂ) * blM r k _ 0 * F.value (blArgs r k _)).re = _
  rw [hargs, hM, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  rfl

/-- Data of a one-rate layer spec of a nozero box. -/
structure BoxLayerData (r k : ℕ) where
  weight : Fin (r + 1) → ℕ
  weight_pos : ∀ i, 0 < weight i
  κ : ℝ
  factor : BoundedAnalyticField (k + r + 1)
  Amax : ℝ
  Amax_pos : 0 < Amax
  stateCenter : ℝ
  stateRadius : ℝ
  stateRadius_pos : 0 < stateRadius
  slack : ℝ
  slack_pos : 0 < slack
  parameterCenter : Space k
  parameterRadius : ℝ
  parameterRadius_pos : 0 < parameterRadius
  profileRadius : ℝ
  profileRadius_pos : 0 < profileRadius
  room : ∀ (t z : ℂ) (E H : ComplexSpace (r + 1)) (η : ComplexSpace k),
    (∃ s ∈ Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < slack) →
    ‖E‖ < profileRadius → ‖H‖ < profileRadius →
    ‖z - (stateCenter : ℂ)‖ < stateRadius + 2 * slack →
    ‖η - complexify parameterCenter‖ < parameterRadius →
      Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
        (fun _ : Fin 1 => z)) η ∈ (boxLayerField factor κ Amax Amax_pos).domain

namespace BoxLayerData

variable (L : BoxLayerData r k)

/-- The charge list of all monomials. -/
def charges : ChargeList := ⟨r + 1, L.weight, L.weight_pos⟩

/-- The layer spec. -/
def spec : LayerSpec where
  left := L.charges
  right := L.charges
  ordinaryDimension := k
  base := zeroBase k L.stateCenter L.stateRadius L.slack L.stateRadius_pos L.slack_pos
    L.parameterCenter L.parameterRadius L.parameterRadius_pos
  field := boxLayerField L.factor L.κ L.Amax L.Amax_pos
  profileRadius := L.profileRadius
  profileRadius_positive := L.profileRadius_pos
  zero_layers := fun t z η => boxLayerField_zero_layers _ _ _ _ t z η
  larger_room := fun t z E H η ht hE hH hz hη => L.room t z E H η ht hE hH hz hη

theorem spec_base_zero : ∀ w, L.spec.base.field.realValue w = 0 := fun w =>
  zeroField_realValue _ w

end BoxLayerData

#print axioms boxLayerField
#print axioms boxLayerField_realValue
#print axioms BoxLayerData.spec

end Hilbert16.BoxKernels
