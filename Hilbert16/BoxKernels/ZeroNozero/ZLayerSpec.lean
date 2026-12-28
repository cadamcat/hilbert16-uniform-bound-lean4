import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.BaseLayer.BaseKernel
import Hilbert16.BoxKernels.BaseLayer.SmallBaseFlow
/-!
# One-rate layer specs of nozero boxes with zero time exponent

On a long passage of a nozero box with zero time exponent, in the oriented
logarithmic clock `θ = σ log τ` of length `Lm`, the normalized equation is
`z_s = b f(η, 0, z) + q · D b' (f(η, X, z) - f(η, 0, z))` with `b = σ B Lm`,
`b' = σ B` and rate `q = Lm / D`. The first term is a small autonomous base
field; the second vanishes at zero layers. Every profile decays from one
end, so both charge lists contain all profiles with weights `D |r_j|`, and a
profile carries its amplitude on its decaying side. The ordinary block of
the spec is `(η, b, b')`.
Source: 10-terminal.tex:159-178.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Metric

variable {r k : ℕ}

section Proj

variable (r k)

/-- Argument space of the zero-exponent layer field: time, left and right
amplitudes of the `r` profiles, state and the extended ordinary block. -/
abbrev ZLArg := ComplexSpace (1 + r + r + 1 + (k + 2))

def zlE (w : ZLArg r k) : ComplexSpace r := fun i =>
  w (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd 1 i))))

def zlH (w : ZLArg r k) : ComplexSpace r := fun i =>
  w (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd _ i)))

def zlZ (w : ZLArg r k) : ℂ := w (Fin.castAdd _ (Fin.natAdd _ (0 : Fin 1)))

def zlEta (w : ZLArg r k) : ComplexSpace k := fun l => w (Fin.natAdd _ (Fin.castAdd 2 l))

/-- The layer prefactor `b'`. -/
def zlB (w : ZLArg r k) : ℂ := w (Fin.natAdd _ (Fin.natAdd k (1 : Fin 2)))

/-- Factor arguments with the reassembled profiles. -/
def zlArgs (w : ZLArg r k) : ComplexSpace (k + r + 1) :=
  Fin.append (Fin.append (zlEta r k w) (fun j => zlE r k w j + zlH r k w j))
    (fun _ : Fin 1 => zlZ r k w)

/-- Factor arguments with zero profiles. -/
def zlArgs0 (w : ZLArg r k) : ComplexSpace (k + r + 1) :=
  Fin.append (Fin.append (zlEta r k w) (0 : ComplexSpace r)) (fun _ : Fin 1 => zlZ r k w)

/-- Argument space of the base field: time, state and the extended ordinary
block. -/
abbrev ZBArg := ComplexSpace (1 + 1 + (k + 2))

def zbZ (w : ZBArg k) : ℂ := w (Fin.castAdd _ (Fin.natAdd 1 (0 : Fin 1)))

def zbEta (w : ZBArg k) : ComplexSpace k := fun l => w (Fin.natAdd _ (Fin.castAdd 2 l))

/-- The base prefactor `b`. -/
def zbB (w : ZBArg k) : ℂ := w (Fin.natAdd _ (Fin.natAdd k (0 : Fin 2)))

def zbArgs (w : ZBArg k) : ComplexSpace (k + r + 1) :=
  Fin.append (Fin.append (zbEta k w) (0 : ComplexSpace r)) (fun _ : Fin 1 => zbZ k w)

end Proj

theorem zlCoord_analytic (j : Fin (1 + r + r + 1 + (k + 2))) (w : ZLArg r k) :
    AnalyticAt ℂ (fun w : ZLArg r k => w j) w :=
  (ContinuousLinearMap.proj j : ZLArg r k →L[ℂ] ℂ).analyticAt w

theorem zbCoord_analytic (j : Fin (1 + 1 + (k + 2))) (w : ZBArg k) :
    AnalyticAt ℂ (fun w : ZBArg k => w j) w :=
  (ContinuousLinearMap.proj j : ZBArg k →L[ℂ] ℂ).analyticAt w

theorem zlArgs_analytic (w : ZLArg r k) : AnalyticAt ℂ (zlArgs r k) w := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp only [zlArgs, Fin.append_left, zlEta]; exact zlCoord_analytic _ _
    · simp only [zlArgs, Fin.append_left, Fin.append_right, zlE, zlH]
      exact (zlCoord_analytic _ _).add (zlCoord_analytic _ _)
  · simp only [zlArgs, Fin.append_right, zlZ]; exact zlCoord_analytic _ _

theorem zlArgs0_analytic (w : ZLArg r k) : AnalyticAt ℂ (zlArgs0 r k) w := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp only [zlArgs0, Fin.append_left, zlEta]; exact zlCoord_analytic _ _
    · simp only [zlArgs0, Fin.append_left, Fin.append_right]
      exact analyticAt_const
  · simp only [zlArgs0, Fin.append_right, zlZ]; exact zlCoord_analytic _ _

theorem zbArgs_analytic (w : ZBArg k) : AnalyticAt ℂ (zbArgs r k) w := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp only [zbArgs, Fin.append_left, zbEta]; exact zbCoord_analytic _ _
    · simp only [zbArgs, Fin.append_left, Fin.append_right]
      exact analyticAt_const
  · simp only [zbArgs, Fin.append_right, zbZ]; exact zbCoord_analytic _ _

theorem real_of_im_zero {n : ℕ} (y : ComplexSpace n) (hy : ∀ j, (y j).im = 0) :
    (fun j => ((y j).re : ℂ)) = y := by
  funext j
  exact Complex.ext (by simp) (by simp [hy j])

theorem field_real_im {n : ℕ} (F : BoundedAnalyticField n) (y : ComplexSpace n)
    (hy : ∀ j, (y j).im = 0) (hd : y ∈ F.domain) : (F.value y).im = 0 := by
  have h := F.real_values (fun j => (y j).re) (by rw [real_of_im_zero y hy]; exact hd)
  rwa [real_of_im_zero y hy] at h

/-- The zero-exponent layer field `κ b' (F(η, E + H, z) - F(η, 0, z))` on the
part of the argument space where `|b'| < Bmax` and both factor arguments lie
in the factor domain. -/
def zLayerField (F : BoundedAnalyticField (k + r + 1)) (κ : ℝ) (Bmax : ℝ) (hB : 0 < Bmax) :
    BoundedAnalyticField (1 + r + r + 1 + (k + 2)) where
  domain := {w | ‖zlB r k w‖ < Bmax} ∩ zlArgs r k ⁻¹' F.domain ∩ zlArgs0 r k ⁻¹' F.domain
  domain_open := by
    refine IsOpen.inter (IsOpen.inter ?_ ?_) ?_
    · exact isOpen_lt (continuous_apply _).norm continuous_const
    · exact F.domain_open.preimage
        (continuous_iff_continuousAt.mpr fun w => (zlArgs_analytic w).continuousAt)
    · exact F.domain_open.preimage
        (continuous_iff_continuousAt.mpr fun w => (zlArgs0_analytic w).continuousAt)
  value := fun w => (κ : ℂ) * zlB r k w * (F.value (zlArgs r k w) - F.value (zlArgs0 r k w))
  analytic := by
    intro w hw
    exact (analyticAt_const.mul (zlCoord_analytic _ w)).mul
      ((AnalyticAt.comp (g := F.value) (f := zlArgs r k) (F.analytic _ hw.1.2)
        (zlArgs_analytic w)).sub
       (AnalyticAt.comp (g := F.value) (f := zlArgs0 r k) (F.analytic _ hw.2)
        (zlArgs0_analytic w)))
  bound := |κ| * Bmax * (2 * F.bound) + 1
  bound_positive := by have := F.bound_positive; positivity
  bounded := by
    intro w hw
    obtain ⟨⟨h0, h1⟩, h2⟩ := hw
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hF : ‖F.value (zlArgs r k w) - F.value (zlArgs0 r k w)‖ ≤ 2 * F.bound := by
      have := norm_sub_le (F.value (zlArgs r k w)) (F.value (zlArgs0 r k w))
      linarith [F.bounded _ h1, F.bounded _ h2]
    have : |κ| * ‖zlB r k w‖ * ‖F.value (zlArgs r k w) - F.value (zlArgs0 r k w)‖ ≤
        |κ| * Bmax * (2 * F.bound) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h0.le (abs_nonneg _)) hF (norm_nonneg _)
        (by have := F.bound_positive; positivity)
    linarith
  real_values := by
    intro x hx
    have hA : ∀ j, (zlArgs r k (fun j => (x j : ℂ)) j).im = 0 := by
      intro j
      refine Fin.addCases (fun m => ?_) (fun m => ?_) j
      · refine Fin.addCases (fun l => ?_) (fun i => ?_) m
        · simp [zlArgs, zlEta]
        · simp [zlArgs, zlE, zlH]
      · simp [zlArgs, zlZ]
    have hA0 : ∀ j, (zlArgs0 r k (fun j => (x j : ℂ)) j).im = 0 := by
      intro j
      refine Fin.addCases (fun m => ?_) (fun m => ?_) j
      · refine Fin.addCases (fun l => ?_) (fun i => ?_) m
        · simp [zlArgs0, zlEta]
        · simp [zlArgs0]
      · simp [zlArgs0, zlZ]
    have hv := field_real_im F _ hA hx.1.2
    have hv0 := field_real_im F _ hA0 hx.2
    have hM : (zlB r k (fun j => (x j : ℂ))).im = 0 := by simp [zlB]
    simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, hv, hv0, hM, sub_zero,
      Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_mul, add_zero]

theorem zLayerField_zero_layers (F : BoundedAnalyticField (k + r + 1)) (κ Bmax : ℝ)
    (hB : 0 < Bmax) (t z : ℂ) (η : ComplexSpace (k + 2)) :
    (zLayerField F κ Bmax hB).value (Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => t) (0 : ComplexSpace r)) (0 : ComplexSpace r))
        (fun _ : Fin 1 => z)) η) = 0 := by
  show (κ : ℂ) * zlB r k _ * (F.value (zlArgs r k _) - F.value (zlArgs0 r k _)) = 0
  have : zlArgs r k (Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => t) (0 : ComplexSpace r)) (0 : ComplexSpace r))
        (fun _ : Fin 1 => z)) η) = zlArgs0 r k (Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => t) (0 : ComplexSpace r)) (0 : ComplexSpace r))
        (fun _ : Fin 1 => z)) η) := by
    funext j
    refine Fin.addCases (fun m => ?_) (fun m => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun i => ?_) m
      · simp [zlArgs, zlArgs0]
      · simp [zlArgs, zlArgs0, zlE, zlH]
    · simp [zlArgs, zlArgs0]
  rw [this, sub_self, mul_zero]

/-- The ordinary part of an extended ordinary block. -/
def extEta (η : Space (k + 2)) : Space k := fun l => η (Fin.castAdd 2 l)

/-- Real values of the zero-exponent layer field at real block arguments. -/
theorem zLayerField_realValue (F : BoundedAnalyticField (k + r + 1)) (κ Bmax : ℝ)
    (hB : 0 < Bmax) (t : ℝ) (E H : Space r) (z : ℝ) (η : Space (k + 2)) :
    (zLayerField F κ Bmax hB).realValue (Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => t) E) H) (fun _ : Fin 1 => z)) η) =
      κ * η (Fin.natAdd k 1) *
        (F.realValue (Fin.append (Fin.append (extEta η) (fun j => E j + H j))
          (fun _ : Fin 1 => z)) -
         F.realValue (Fin.append (Fin.append (extEta η) (0 : Space r)) (fun _ : Fin 1 => z))) := by
  set w : ZLArg r k := fun j => ((Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => t) E) H) (fun _ : Fin 1 => z)) η j : ℝ) : ℂ) with hw
  have hargs : zlArgs r k w = fun j => ((Fin.append (Fin.append (extEta η) (fun j => E j + H j))
        (fun _ : Fin 1 => z) j : ℝ) : ℂ) := by
    funext j
    refine Fin.addCases (fun m => ?_) (fun m => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun i => ?_) m
      · simp [hw, zlArgs, zlEta, extEta]
      · simp [hw, zlArgs, zlE, zlH]
    · simp [hw, zlArgs, zlZ]
  have hargs0 : zlArgs0 r k w = fun j => ((Fin.append (Fin.append (extEta η) (0 : Space r))
        (fun _ : Fin 1 => z) j : ℝ) : ℂ) := by
    funext j
    refine Fin.addCases (fun m => ?_) (fun m => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun i => ?_) m
      · simp [hw, zlArgs0, zlEta, extEta]
      · simp [hw, zlArgs0]
    · simp [hw, zlArgs0, zlZ]
  have hM : zlB r k w = ((η (Fin.natAdd k 1) : ℝ) : ℂ) := by
    simp [hw, zlB]
  show ((κ : ℂ) * zlB r k w * (F.value (zlArgs r k w) - F.value (zlArgs0 r k w))).re = _
  rw [hargs, hargs0, hM, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re]
  rfl

/-- The zero-exponent base field `b F(η, 0, z)` where `|b| < bmax` and the
factor arguments lie in the factor domain. -/
def zBaseField (F : BoundedAnalyticField (k + r + 1)) (bmax : ℝ) (hb : 0 < bmax) :
    BoundedAnalyticField (1 + 1 + (k + 2)) where
  domain := {w | ‖zbB k w‖ < bmax} ∩ zbArgs r k ⁻¹' F.domain
  domain_open := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_lt (continuous_apply _).norm continuous_const
    · exact F.domain_open.preimage
        (continuous_iff_continuousAt.mpr fun w => (zbArgs_analytic w).continuousAt)
  value := fun w => zbB k w * F.value (zbArgs r k w)
  analytic := by
    intro w hw
    exact (zbCoord_analytic _ w).mul
      (AnalyticAt.comp (g := F.value) (f := zbArgs r k) (F.analytic _ hw.2) (zbArgs_analytic w))
  bound := bmax * F.bound
  bound_positive := by have := F.bound_positive; positivity
  bounded := by
    intro w hw
    rw [norm_mul]
    exact mul_le_mul hw.1.le (F.bounded _ hw.2) (norm_nonneg _) hb.le
  real_values := by
    intro x hx
    have hA : ∀ j, (zbArgs r k (fun j => (x j : ℂ)) j).im = 0 := by
      intro j
      refine Fin.addCases (fun m => ?_) (fun m => ?_) j
      · refine Fin.addCases (fun l => ?_) (fun i => ?_) m
        · simp [zbArgs, zbEta]
        · simp [zbArgs]
      · simp [zbArgs, zbZ]
    have hv := field_real_im F _ hA hx.2
    have hM : (zbB k (fun j => (x j : ℂ))).im = 0 := by simp [zbB]
    simp only [Complex.mul_im, hv, hM, mul_zero, zero_mul, add_zero]

/-- Real values of the base field. -/
theorem zBaseField_realValue (F : BoundedAnalyticField (k + r + 1)) (bmax : ℝ) (hb : 0 < bmax)
    (t z : ℝ) (η : Space (k + 2)) :
    (zBaseField (r := r) F bmax hb).realValue (baseArgs t z η) =
      η (Fin.natAdd k 0) *
        F.realValue (Fin.append (Fin.append (extEta η) (0 : Space r)) (fun _ : Fin 1 => z)) := by
  set w : ZBArg k := fun j => ((baseArgs t z η j : ℝ) : ℂ) with hw
  have hargs : zbArgs r k w = fun j => ((Fin.append (Fin.append (extEta η) (0 : Space r))
        (fun _ : Fin 1 => z) j : ℝ) : ℂ) := by
    funext j
    refine Fin.addCases (fun m => ?_) (fun m => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun i => ?_) m
      · simp [hw, zbArgs, zbEta, extEta, baseArgs]
      · simp [hw, zbArgs]
    · simp [hw, zbArgs, zbZ, baseArgs]
      rfl
  have hM : zbB k w = ((η (Fin.natAdd k 0) : ℝ) : ℂ) := by
    simp [hw, zbB, baseArgs]
  show (zbB k w * F.value (zbArgs r k w)).re = _
  rw [hargs, hM, Complex.re_ofReal_mul]
  rfl

/-- Data of a one-rate layer spec of a nozero box with zero time exponent. -/
structure ZLayerData (r k : ℕ) where
  weight : Fin r → ℕ
  weight_pos : ∀ i, 0 < weight i
  κ : ℝ
  factor : BoundedAnalyticField (k + r + 1)
  bmax : ℝ
  bmax_pos : 0 < bmax
  Bmax : ℝ
  Bmax_pos : 0 < Bmax
  stateCenter : ℝ
  stateRadius : ℝ
  stateRadius_pos : 0 < stateRadius
  stateBound : ℝ
  slack : ℝ
  slack_pos : 0 < slack
  parameterCenter : Space (k + 2)
  parameterRadius : ℝ
  parameterRadius_pos : 0 < parameterRadius
  profileRadius : ℝ
  profileRadius_pos : 0 < profileRadius
  small : stateRadius + 6 * (zBaseField (r := r) factor bmax bmax_pos).bound + slack < stateBound
  base_room : ∀ (t z : ℂ) (η : ComplexSpace (k + 2)),
    (∃ s ∈ Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < slack) →
    ‖z - (stateCenter : ℂ)‖ < stateBound →
    ‖η - complexify parameterCenter‖ < parameterRadius →
      Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => z)) η ∈
        (zBaseField (r := r) factor bmax bmax_pos).domain
  layer_room : ∀ (t z : ℂ) (E H : ComplexSpace r) (η : ComplexSpace (k + 2)),
    (∃ s ∈ Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < slack) →
    ‖E‖ < profileRadius → ‖H‖ < profileRadius →
    ‖z - (stateCenter : ℂ)‖ < stateBound →
    ‖η - complexify parameterCenter‖ < parameterRadius →
      Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
        (fun _ : Fin 1 => z)) η ∈ (zLayerField factor κ Bmax Bmax_pos).domain

namespace ZLayerData

variable (L : ZLayerData r k)

/-- The autonomous base data. -/
def autoBase : AutoBaseData (k + 2) where
  field := zBaseField (r := r) L.factor L.bmax L.bmax_pos
  autonomous := fun t t' z η => by
    rw [zBaseField_realValue, zBaseField_realValue]
  stateCenter := L.stateCenter
  stateRadius := L.stateRadius
  stateRadius_pos := L.stateRadius_pos
  parameterCenter := L.parameterCenter
  parameterRadius := L.parameterRadius
  parameterRadius_pos := L.parameterRadius_pos
  stateBound := L.stateBound
  stateSlack := L.slack
  stateSlack_pos := L.slack_pos
  room := L.base_room
  small := L.small

/-- The charge list of all profiles. -/
def charges : ChargeList := ⟨r, L.weight, L.weight_pos⟩

/-- The layer spec. -/
def spec : LayerSpec where
  left := L.charges
  right := L.charges
  ordinaryDimension := k + 2
  base := L.autoBase.toRegularBaseFlow
  field := zLayerField L.factor L.κ L.Bmax L.Bmax_pos
  profileRadius := L.profileRadius
  profileRadius_positive := L.profileRadius_pos
  zero_layers := fun t z η => zLayerField_zero_layers _ _ _ _ t z η
  larger_room := fun t z E H η ht hE hH hz hη => L.layer_room t z E H η ht hE hH hz hη

theorem spec_base_realValue (t z : ℝ) (η : Space (k + 2)) :
    L.spec.base.field.realValue (baseArgs t z η) =
      η (Fin.natAdd k 0) * L.factor.realValue
        (Fin.append (Fin.append (extEta η) (0 : Space r)) (fun _ : Fin 1 => z)) :=
  zBaseField_realValue L.factor L.bmax L.bmax_pos t z η

end ZLayerData

#print axioms zLayerField
#print axioms zLayerField_realValue
#print axioms zBaseField_realValue
#print axioms ZLayerData.spec

end Hilbert16.BoxKernels
