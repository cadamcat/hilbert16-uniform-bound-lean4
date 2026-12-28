import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.Pending.InnerBallLipschitz
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Power-clock passages of a nozero box

In a nozero box `D z = B τ^λ f(X, z)` with `λ ≠ 0` and `X_j = b_j τ^{r_j}`,
the coefficient `v = B τ^λ` is a regular clock: `dz/dv = f(X, z)/λ`. Over a
passage from `v₀` to `v₀ + Δ = c v₀`, in normalized time `s`, the state
solves `z_s = (Δ/λ) f(η, Y ⊙ (1 + (c - 1) s)^μ, z)` with `μ_j = r_j/λ` and
`Y` the profiles at the start. The increment `Δ` is small by the integrated
nozero bound, so this is a small scalar field on a fixed state tube; its
transfer is analytic, and running the passage backwards (increment `-Δ`,
ratio `1/c`, profiles at the end) inverts it, so the transfer has nonzero
derivative in the input state.
Source: 10-terminal.tex:143-194.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology NNReal

theorem rpow_analyticAt_of_pos {t : ℝ} (ht : 0 < t) (q : ℝ) :
    AnalyticAt ℝ (fun x => Real.rpow x q) t := by
  have ha : AnalyticAt ℝ (fun x => Real.exp (Real.log x * q)) t :=
    analyticAt_rexp.comp ((analyticAt_log ht).mul analyticAt_const)
  apply ha.congr
  filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
  exact (Real.rpow_def_of_pos hx q).symm

/-- Points all of whose sections over a compact set lie in an open set form
an open set. -/
theorem isOpen_forall_mem_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {U : Set (X × Y)} (hU : IsOpen U) :
    IsOpen {x | ∀ y ∈ K, (x, y) ∈ U} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact hK.eventually_forall_of_forall_eventually fun y hy =>
    hU.mem_nhds (hx y hy)

section Blocks

variable {r k : ℕ}

/-- Parameters of a power-clock passage: increment, ratio, start profiles and
ordinary block. -/
abbrev ClockPar (r k : ℕ) := Space (1 + 1 + r + k)

def clockPar (Δ c : ℝ) (Y : Space r) (η : Space k) : ClockPar r k :=
  Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => Δ) (fun _ : Fin 1 => c)) Y) η

def cpInc (p : ClockPar r k) : ℝ := p (Fin.castAdd k (Fin.castAdd r (Fin.castAdd 1 0)))
def cpRatio (p : ClockPar r k) : ℝ := p (Fin.castAdd k (Fin.castAdd r (Fin.natAdd 1 0)))
def cpStart (p : ClockPar r k) : Space r := fun j => p (Fin.castAdd k (Fin.natAdd (1 + 1) j))
def cpOrd (p : ClockPar r k) : Space k := fun l => p (Fin.natAdd (1 + 1 + r) l)

@[simp] theorem cpInc_clockPar (Δ c : ℝ) (Y : Space r) (η : Space k) :
    cpInc (clockPar Δ c Y η) = Δ := by simp only [cpInc, clockPar, Fin.append_left]
@[simp] theorem cpRatio_clockPar (Δ c : ℝ) (Y : Space r) (η : Space k) :
    cpRatio (clockPar Δ c Y η) = c := by
  simp only [cpRatio, clockPar, Fin.append_left, Fin.append_right]
@[simp] theorem cpStart_clockPar (Δ c : ℝ) (Y : Space r) (η : Space k) :
    cpStart (clockPar Δ c Y η) = Y := by funext j; simp [cpStart, clockPar]
@[simp] theorem cpOrd_clockPar (Δ c : ℝ) (Y : Space r) (η : Space k) :
    cpOrd (clockPar Δ c Y η) = η := by funext l; simp [cpOrd, clockPar]

theorem cpInc_analytic (p : ClockPar r k) : AnalyticAt ℝ (cpInc (r := r) (k := k)) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1 + r + k) => ℝ) _).analyticAt p
theorem cpRatio_analytic (p : ClockPar r k) : AnalyticAt ℝ (cpRatio (r := r) (k := k)) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1 + r + k) => ℝ) _).analyticAt p
theorem cpStart_coord_analytic (j : Fin r) (p : ClockPar r k) :
    AnalyticAt ℝ (fun p : ClockPar r k => cpStart p j) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1 + r + k) => ℝ) _).analyticAt p
theorem cpOrd_coord_analytic (l : Fin k) (p : ClockPar r k) :
    AnalyticAt ℝ (fun p : ClockPar r k => cpOrd p l) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1 + r + k) => ℝ) _).analyticAt p

/-- Normalized profiles along a power-clock passage. -/
def clockProfiles (μ : Fin r → ℝ) (c s : ℝ) (Y : Space r) : Space r :=
  fun j => Y j * Real.rpow (1 + (c - 1) * s) (μ j)

end Blocks

/-- The data of a power-clock passage family: the bounded factor with its
center and larger room, the exponent ratios, a bound on the increment and a
time slack. -/
structure ClockFlowData (r k : ℕ) where
  field : BoundedAnalyticField (k + r + 1)
  center : ComplexSpace (k + r + 1)
  radius : ℝ
  radius_pos : 0 < radius
  room : ball center (2 * radius) ⊆ field.domain
  imag_small : |(center (Fin.last _)).im| < radius
  lam : ℝ
  lam_ne : lam ≠ 0
  μ : Fin r → ℝ
  inc : ℝ
  inc_pos : 0 < inc
  inc_small : inc * field.bound / |lam| < radius / 2
  slack : ℝ
  slack_pos : 0 < slack

namespace ClockFlowData

variable {r k : ℕ} (C : ClockFlowData r k)

/-- The ordinary-and-profile part of the factor center. -/
def ordCenter : ComplexSpace (k + r) := fun i => C.center (Fin.castAdd 1 i)

/-- The real state center and the radius of the real state tube inside the
ball of radius `3/2` times the room radius. -/
def stateCenter : ℝ := (C.center (Fin.last _)).re
def stateRadius : ℝ := Real.sqrt ((3 / 2 * C.radius) ^ 2 - (C.center (Fin.last _)).im ^ 2)

/-- Factor arguments at a parameter, normalized time and state. -/
def args (p : ClockPar r k) (s z : ℝ) : Space (k + r + 1) :=
  Fin.append (Fin.append (cpOrd p) (clockProfiles C.μ (cpRatio p) s (cpStart p)))
    (fun _ : Fin 1 => z)

/-- Admitted passage parameters. -/
def params : Set (ClockPar r k) :=
  {p | |cpInc p| < C.inc ∧ ∀ s ∈ Icc (-C.slack) (1 + C.slack),
    0 < 1 + (cpRatio p - 1) * s ∧
    ‖complexify (Fin.append (cpOrd p) (clockProfiles C.μ (cpRatio p) s (cpStart p))) -
      C.ordCenter‖ < 3 / 2 * C.radius}

/-- The normalized power-clock field. -/
def fieldFn (w : ClockPar r k × ℝ × ℝ) : ℝ :=
  cpInc w.1 / C.lam * C.field.realValue (C.args w.1 w.2.1 w.2.2)

theorem stateRadius_pos : 0 < C.stateRadius := by
  have h := C.imag_small
  have hr := C.radius_pos
  unfold stateRadius
  apply Real.sqrt_pos.mpr
  have h1 : (C.center (Fin.last _)).im ^ 2 < C.radius ^ 2 := by
    have := abs_lt.mp h
    nlinarith
  nlinarith

theorem state_norm_lt {z : ℝ} (hz : |z - C.stateCenter| < C.stateRadius) :
    ‖(z : ℂ) - C.center (Fin.last _)‖ < 3 / 2 * C.radius := by
  set w := C.center (Fin.last _) with hw
  have hr := C.radius_pos
  have him := C.imag_small
  have hnn : 0 ≤ (3 / 2 * C.radius) ^ 2 - w.im ^ 2 := by
    have := abs_lt.mp him
    nlinarith
  have hsq : (z - w.re) ^ 2 < (3 / 2 * C.radius) ^ 2 - w.im ^ 2 := by
    have h0 : 0 ≤ |z - w.re| := abs_nonneg _
    have h1 : |z - w.re| < Real.sqrt ((3 / 2 * C.radius) ^ 2 - w.im ^ 2) := hz
    have h2 := Real.sq_sqrt hnn
    have h3 : |z - w.re| ^ 2 < Real.sqrt ((3 / 2 * C.radius) ^ 2 - w.im ^ 2) ^ 2 := by
      exact pow_lt_pow_left₀ h1 h0 (by norm_num)
    rw [h2, sq_abs] at h3
    exact h3
  have hnorm : ‖(z : ℂ) - w‖ = Real.sqrt ((z - w.re) ^ 2 + w.im ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    ring
  rw [hnorm]
  have h3 : 0 < 3 / 2 * C.radius := by linarith
  rw [Real.sqrt_lt' h3]
  linarith

theorem args_mem {p : ClockPar r k} (hp : p ∈ C.params) {s : ℝ}
    (hs : s ∈ Icc (-C.slack) (1 + C.slack)) {z : ℝ} (hz : |z - C.stateCenter| < C.stateRadius) :
    complexify (C.args p s z) ∈ ball C.center (3 / 2 * C.radius) := by
  have h1 := (hp.2 s hs).2
  have h2 := C.state_norm_lt hz
  have hr : 0 < 3 / 2 * C.radius := by linarith [C.radius_pos]
  rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
  intro i
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · have hm := (pi_norm_lt_iff hr).mp h1 m
    simp only [args, complexify_append, Pi.sub_apply, Fin.append_left] at hm ⊢
    exact hm
  · have hm0 : m = 0 := Subsingleton.elim _ _
    subst hm0
    simp only [args, complexify_append, Pi.sub_apply, Fin.append_right]
    have : (Fin.natAdd (k + r) (0 : Fin 1)) = Fin.last _ := rfl
    rw [this]
    exact h2

theorem args_domain {p : ClockPar r k} (hp : p ∈ C.params) {s : ℝ}
    (hs : s ∈ Icc (-C.slack) (1 + C.slack)) {z : ℝ} (hz : |z - C.stateCenter| < C.stateRadius) :
    complexify (C.args p s z) ∈ C.field.domain := by
  apply C.room
  have h := C.args_mem hp hs hz
  exact ball_subset_ball (by linarith [C.radius_pos]) h

theorem realValue_abs_le {x : Space (k + r + 1)} (hx : complexify x ∈ C.field.domain) :
    |C.field.realValue x| ≤ C.field.bound := by
  have h := C.field.bounded _ hx
  calc |C.field.realValue x| = |(C.field.value (fun j => (x j : ℂ))).re| := rfl
    _ ≤ ‖C.field.value (fun j => (x j : ℂ))‖ := Complex.abs_re_le_norm _
    _ ≤ C.field.bound := h

theorem params_open : IsOpen C.params := by
  set U : Set (ClockPar r k × ℝ) := {w | 0 < 1 + (cpRatio w.1 - 1) * w.2 ∧
    ‖complexify (Fin.append (cpOrd w.1) (clockProfiles C.μ (cpRatio w.1) w.2 (cpStart w.1))) -
      C.ordCenter‖ < 3 / 2 * C.radius} with hU
  have hb : Continuous (fun w : ClockPar r k × ℝ => 1 + (cpRatio w.1 - 1) * w.2) := by
    have : Continuous (fun w : ClockPar r k × ℝ => cpRatio w.1) :=
      (continuous_apply _).comp continuous_fst
    fun_prop
  set A : Set (ClockPar r k × ℝ) := {w | 0 < 1 + (cpRatio w.1 - 1) * w.2} with hA
  have hAo : IsOpen A := isOpen_lt continuous_const hb
  have hg : ContinuousOn (fun w : ClockPar r k × ℝ =>
      ‖complexify (Fin.append (cpOrd w.1) (clockProfiles C.μ (cpRatio w.1) w.2 (cpStart w.1))) -
        C.ordCenter‖) A := by
    intro w hw
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.norm
    apply ContinuousAt.sub _ continuousAt_const
    apply continuousAt_pi.mpr
    intro i
    simp only [complexify]
    apply Complex.continuous_ofReal.continuousAt.comp
    refine Fin.addCases (fun m => ?_) (fun m => ?_) i
    · simp only [Fin.append_left]
      exact ((continuous_apply _).comp continuous_fst).continuousAt
    · simp only [Fin.append_right, clockProfiles]
      apply ContinuousAt.mul ((continuous_apply _).comp continuous_fst).continuousAt
      have hpos : 0 < 1 + (cpRatio w.1 - 1) * w.2 := hw
      exact ContinuousAt.comp (f := fun w : ClockPar r k × ℝ => 1 + (cpRatio w.1 - 1) * w.2)
        (g := fun x => Real.rpow x (C.μ m)) (rpow_analyticAt_of_pos hpos (C.μ m)).continuousAt
        hb.continuousAt
  have hUo : IsOpen U := by
    have := hg.isOpen_inter_preimage hAo (isOpen_Iio (a := 3 / 2 * C.radius))
    convert this using 1
    ext w
    simp only [hU, hA, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Iio]
  have h2 := isOpen_forall_mem_compact (X := ClockPar r k) (isCompact_Icc
    (a := -C.slack) (b := 1 + C.slack)) hUo
  have h1 : IsOpen {p : ClockPar r k | |cpInc p| < C.inc} :=
    isOpen_lt ((continuous_apply _).abs) continuous_const
  convert h1.inter h2 using 1
  ext p
  simp only [params, hU, mem_inter_iff, mem_setOf_eq]

theorem args_analytic {w : ClockPar r k × ℝ × ℝ}
    (hpos : 0 < 1 + (cpRatio w.1 - 1) * w.2.1) :
    AnalyticAt ℝ (fun w : ClockPar r k × ℝ × ℝ => C.args w.1 w.2.1 w.2.2) w := by
  have hb : AnalyticAt ℝ (fun w : ClockPar r k × ℝ × ℝ => 1 + (cpRatio w.1 - 1) * w.2.1) w :=
    analyticAt_const.add (((cpRatio_analytic _).comp analyticAt_fst).sub analyticAt_const |>.mul
      (analyticAt_fst.comp analyticAt_snd))
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp only [args, Fin.append_left]
      exact (cpOrd_coord_analytic l _).comp analyticAt_fst
    · simp only [args, Fin.append_left, Fin.append_right, clockProfiles]
      exact ((cpStart_coord_analytic j _).comp analyticAt_fst).mul
        (AnalyticAt.comp (f := fun w : ClockPar r k × ℝ × ℝ => 1 + (cpRatio w.1 - 1) * w.2.1)
          (g := fun x => Real.rpow x (C.μ j)) (rpow_analyticAt_of_pos hpos (C.μ j)) hb)
  · simp only [args, Fin.append_right]
    exact analyticAt_snd.comp analyticAt_snd

theorem fieldFn_analytic : AnalyticOnNhd ℝ C.fieldFn
    {w | w.1 ∈ C.params ∧ w.2.1 ∈ Ioo (-C.slack) (1 + C.slack) ∧
      |w.2.2 - C.stateCenter| < C.stateRadius} := by
  intro w hw
  have hs : w.2.1 ∈ Icc (-C.slack) (1 + C.slack) := Ioo_subset_Icc_self hw.2.1
  have hpos := (hw.1.2 w.2.1 hs).1
  have hdom := C.args_domain hw.1 hs hw.2.2
  have hG := bounded_field_real_analytic C.field _ hdom
  exact (((cpInc_analytic _).comp analyticAt_fst).div analyticAt_const C.lam_ne).mul
    (AnalyticAt.comp (g := C.field.realValue) hG (C.args_analytic hpos))

theorem fieldFn_bounded {p : ClockPar r k} (hp : p ∈ C.params) {s : ℝ}
    (hs : s ∈ Ioo (-C.slack) (1 + C.slack)) {z : ℝ}
    (hz : |z - C.stateCenter| < C.stateRadius) :
    |C.fieldFn (p, s, z)| ≤ C.inc * C.field.bound / |C.lam| := by
  have hdom := C.args_domain hp (Ioo_subset_Icc_self hs) hz
  have h1 := C.realValue_abs_le hdom
  have hl := abs_pos.mpr C.lam_ne
  have hB := C.field.bound_positive
  show |cpInc p / C.lam * C.field.realValue (C.args p s z)| ≤ _
  rw [abs_mul, abs_div]
  have h2 : |cpInc p| / |C.lam| ≤ C.inc / |C.lam| :=
    div_le_div_of_nonneg_right hp.1.le hl.le
  calc |cpInc p| / |C.lam| * |C.field.realValue (C.args p s z)|
      ≤ C.inc / |C.lam| * C.field.bound :=
        mul_le_mul h2 h1 (abs_nonneg _) (div_nonneg C.inc_pos.le hl.le)
    _ = C.inc * C.field.bound / |C.lam| := by ring

/-- The Lipschitz constant of the field in the state. -/
def lipConst : ℝ := C.inc / |C.lam| * (4 * C.field.bound / (2 * C.radius - 3 / 2 * C.radius))

theorem lipConst_nonneg : 0 ≤ C.lipConst := by
  have hl := abs_pos.mpr C.lam_ne
  have hB := C.field.bound_positive
  have hr := C.radius_pos
  unfold lipConst
  apply mul_nonneg (div_nonneg C.inc_pos.le hl.le)
  apply div_nonneg (by linarith)
  linarith

theorem fieldFn_lipschitz {p : ClockPar r k} (hp : p ∈ C.params) {s : ℝ}
    (hs : s ∈ Ioo (-C.slack) (1 + C.slack)) {z₁ z₂ : ℝ}
    (h₁ : |z₁ - C.stateCenter| < C.stateRadius) (h₂ : |z₂ - C.stateCenter| < C.stateRadius) :
    |C.fieldFn (p, s, z₁) - C.fieldFn (p, s, z₂)| ≤ C.lipConst * |z₁ - z₂| := by
  have hr := C.radius_pos
  have hs' := Ioo_subset_Icc_self hs
  have hm₁ := C.args_mem hp hs' h₁
  have hm₂ := C.args_mem hp hs' h₂
  have hdiff : DifferentiableOn ℂ C.field.value (ball C.center (2 * C.radius)) :=
    fun x hx => (C.field.analytic x (C.room hx)).differentiableAt.differentiableWithinAt
  have hbd : ∀ x ∈ ball C.center (2 * C.radius), ‖C.field.value x‖ ≤ C.field.bound :=
    fun x hx => C.field.bounded x (C.room hx)
  have hL := lipschitz_on_inner_ball (by linarith : 3 / 2 * C.radius < 2 * C.radius) hdiff hbd
    hm₁ hm₂
  have hnorm : ‖complexify (C.args p s z₁) - complexify (C.args p s z₂)‖ ≤ |z₁ - z₂| := by
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro i
    refine Fin.addCases (fun m => ?_) (fun m => ?_) i
    · simp [args, complexify_append, Fin.append_left]
    · simp only [args, complexify_append, Pi.sub_apply, Fin.append_right, complexify]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hre : |C.field.realValue (C.args p s z₁) - C.field.realValue (C.args p s z₂)| ≤
      ‖C.field.value (complexify (C.args p s z₁)) - C.field.value (complexify (C.args p s z₂))‖ := by
    have : C.field.realValue (C.args p s z₁) - C.field.realValue (C.args p s z₂) =
        (C.field.value (complexify (C.args p s z₁)) -
          C.field.value (complexify (C.args p s z₂))).re := by
      rw [Complex.sub_re]; rfl
    rw [this]
    exact Complex.abs_re_le_norm _
  have hl := abs_pos.mpr C.lam_ne
  have hB := C.field.bound_positive
  have hK : 0 ≤ 4 * C.field.bound / (2 * C.radius - 3 / 2 * C.radius) :=
    div_nonneg (by linarith) (by linarith)
  show |cpInc p / C.lam * C.field.realValue (C.args p s z₁) -
    cpInc p / C.lam * C.field.realValue (C.args p s z₂)| ≤ _
  rw [← mul_sub, abs_mul, abs_div]
  have h2 : |cpInc p| / |C.lam| ≤ C.inc / |C.lam| :=
    div_le_div_of_nonneg_right hp.1.le hl.le
  calc |cpInc p| / |C.lam| *
        |C.field.realValue (C.args p s z₁) - C.field.realValue (C.args p s z₂)|
      ≤ C.inc / |C.lam| * ((4 * C.field.bound / (2 * C.radius - 3 / 2 * C.radius)) *
          |z₁ - z₂|) := by
        apply mul_le_mul h2 _ (abs_nonneg _) (div_nonneg C.inc_pos.le hl.le)
        exact hre.trans (hL.trans (mul_le_mul_of_nonneg_left hnorm hK))
    _ = C.lipConst * |z₁ - z₂| := by unfold lipConst; ring

/-- The power-clock passage family as a small scalar field. -/
def flow : SmallFieldFlow (1 + 1 + r + k) where
  params := C.params
  params_open := C.params_open
  center := C.stateCenter
  radius := C.stateRadius
  slack := C.slack
  slack_pos := C.slack_pos
  field := C.fieldFn
  bound := ⟨C.inc * C.field.bound / |C.lam|, by
    have := C.field.bound_positive; have := C.inc_pos; positivity⟩
  lip := ⟨C.lipConst, C.lipConst_nonneg⟩
  analytic := C.fieldFn_analytic
  bounded := fun _ hp _ hs _ hz => C.fieldFn_bounded hp hs hz
  lipschitz := fun _ hp _ hs _ _ h₁ h₂ => C.fieldFn_lipschitz hp hs h₁ h₂

/-- The transfer of a power-clock passage. -/
def transfer (p : ClockPar r k) (z : ℝ) : ℝ := C.flow.transfer (p, z)

theorem transfer_analytic : AnalyticOnNhd ℝ (fun w : ClockPar r k × ℝ => C.transfer w.1 w.2)
    C.flow.inputs := C.flow.transfer_analytic

/-- The reversed passage: negative increment, inverse ratio, profiles at the
end. -/
def rev (p : ClockPar r k) : ClockPar r k :=
  clockPar (-cpInc p) (cpRatio p)⁻¹ (fun j => cpStart p j * Real.rpow (cpRatio p) (C.μ j)) (cpOrd p)

theorem ratio_pos {p : ClockPar r k} (hp : p ∈ C.params) : 0 < cpRatio p := by
  have h := (hp.2 1 ⟨by linarith [C.slack_pos], by linarith [C.slack_pos]⟩).1
  linarith

theorem rev_base {c s : ℝ} (hc : 0 < c) :
    1 + (c⁻¹ - 1) * s = c⁻¹ * (1 + (c - 1) * (1 - s)) := by
  field_simp
  ring

theorem clockProfiles_rev {p : ClockPar r k} (hp : p ∈ C.params) {s : ℝ}
    (hs : 0 < 1 + (cpRatio p - 1) * (1 - s)) :
    clockProfiles C.μ (cpRatio (C.rev p)) s (cpStart (C.rev p)) =
      clockProfiles C.μ (cpRatio p) (1 - s) (cpStart p) := by
  have hc := C.ratio_pos hp
  funext j
  simp only [rev, cpRatio_clockPar, cpStart_clockPar, clockProfiles]
  rw [rev_base hc, Real.rpow_eq_pow, Real.rpow_eq_pow, Real.rpow_eq_pow,
    Real.mul_rpow (inv_nonneg.mpr hc.le) hs.le, Real.inv_rpow hc.le]
  field_simp

theorem rev_mem {p : ClockPar r k} (hp : p ∈ C.params) : C.rev p ∈ C.params := by
  have hc := C.ratio_pos hp
  refine ⟨?_, fun s hs => ?_⟩
  · simp only [rev, cpInc_clockPar, abs_neg]; exact hp.1
  · have hs' : 1 - s ∈ Icc (-C.slack) (1 + C.slack) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h := hp.2 (1 - s) hs'
    refine ⟨?_, ?_⟩
    · show 0 < 1 + (cpRatio (C.rev p) - 1) * s
      simp only [rev, cpRatio_clockPar]
      rw [rev_base hc]
      exact mul_pos (inv_pos.mpr hc) h.1
    · rw [C.clockProfiles_rev hp h.1]
      simp only [rev, cpOrd_clockPar]
      exact h.2

theorem fieldFn_rev {p : ClockPar r k} (hp : p ∈ C.params) {s : ℝ} (z : ℝ)
    (hs : 0 < 1 + (cpRatio p - 1) * (1 - s)) :
    C.fieldFn (C.rev p, s, z) = -C.fieldFn (p, 1 - s, z) := by
  simp only [fieldFn, args]
  rw [C.clockProfiles_rev hp hs]
  simp only [rev, cpInc_clockPar, cpOrd_clockPar]
  ring

/-- The reversed passage returns the transfer to the input. -/
theorem transfer_rev {p : ClockPar r k} {z₀ : ℝ} (h : (p, z₀) ∈ C.flow.inputs)
    (h' : (C.rev p, C.transfer p z₀) ∈ C.flow.inputs) :
    C.transfer (C.rev p) (C.transfer p z₀) = z₀ := by
  obtain ⟨hs0, hs⟩ := C.flow.passage_spec h
  set y : ℝ → ℝ := fun s => C.flow.passage p z₀ (1 - s) with hy
  have hy0 : y 0 = C.transfer p z₀ := by
    simp only [hy, sub_zero]; rfl
  have hp : p ∈ C.params := h.1
  have hyd : ∀ t ∈ Icc (0 : ℝ) 1, |y t - C.flow.center| < C.flow.radius →
      HasDerivAt y (C.flow.field (C.rev p, t, y t)) t := by
    intro t ht _
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd := (hs (1 - t) ht').1
    have hc : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have hcomp : HasDerivAt y (C.flow.field (p, 1 - t, C.flow.passage p z₀ (1 - t)) * -1) t :=
      hd.comp t hc
    have hpos : 0 < 1 + (cpRatio p - 1) * (1 - t) :=
      (hp.2 (1 - t) ⟨by linarith [ht'.1, C.slack_pos], by linarith [ht'.2, C.slack_pos]⟩).1
    have hf : C.flow.field (C.rev p, t, y t) = -C.flow.field (p, 1 - t, C.flow.passage p z₀ (1 - t)) := by
      show C.fieldFn (C.rev p, t, y t) = -C.fieldFn (p, 1 - t, _)
      rw [C.fieldFn_rev hp (y t) hpos]
    rw [hf]
    convert hcomp using 1
    ring
  have hyc : ContinuousOn y (Icc 0 1) := by
    intro t ht
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd := (hs (1 - t) ht').1
    exact (hd.continuousAt.comp (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have hu := C.flow.actual_unique h' y hy0 hyd hyc
  have h1 := hu (right_mem_Icc.mpr zero_le_one)
  simp only [hy, sub_self] at h1
  rw [hs0] at h1
  exact h1.symm

/-- The transfer has nonzero derivative in the input state wherever the
reversed passage is admitted. -/
theorem transfer_hasDerivAt_ne {p : ClockPar r k} {z₀ : ℝ} (h : (p, z₀) ∈ C.flow.inputs)
    (h' : (C.rev p, C.transfer p z₀) ∈ C.flow.inputs) :
    ∃ d : ℝ, HasDerivAt (fun z => C.transfer p z) d z₀ ∧ d ≠ 0 := by
  have hin : ∀ q : ClockPar r k, AnalyticAt ℝ (fun z : ℝ => (q, z)) z₀ := fun q =>
    analyticAt_const.prod analyticAt_id
  have h1 : AnalyticAt ℝ (fun z => C.transfer p z) z₀ :=
    AnalyticAt.comp (g := fun w : ClockPar r k × ℝ => C.transfer w.1 w.2) (C.transfer_analytic _ h)
      (hin p)
  have h2 : AnalyticAt ℝ (fun z => C.transfer (C.rev p) z) (C.transfer p z₀) :=
    AnalyticAt.comp (g := fun w : ClockPar r k × ℝ => C.transfer w.1 w.2) (C.transfer_analytic _ h')
      (analyticAt_const.prod analyticAt_id)
  have hc1 := h1.continuousAt
  have hev : ∀ᶠ z in 𝓝 z₀, C.transfer (C.rev p) (C.transfer p z) = z := by
    have hA : ∀ᶠ z in 𝓝 z₀, (p, z) ∈ C.flow.inputs :=
      ((continuous_const.prodMk continuous_id).continuousAt (x := z₀)).preimage_mem_nhds
        (C.flow.inputs_open.mem_nhds h)
    have hB : ∀ᶠ z in 𝓝 z₀, (C.rev p, C.transfer p z) ∈ C.flow.inputs :=
      ((continuousAt_const.prodMk hc1)).preimage_mem_nhds (C.flow.inputs_open.mem_nhds h')
    filter_upwards [hA, hB] with z hz hz'
    exact C.transfer_rev hz hz'
  refine ⟨deriv (fun z => C.transfer p z) z₀, h1.differentiableAt.hasDerivAt, ?_⟩
  intro h0
  have hcomp : HasDerivAt (fun z => C.transfer (C.rev p) (C.transfer p z))
      (deriv (fun z => C.transfer (C.rev p) z) (C.transfer p z₀) *
        deriv (fun z => C.transfer p z) z₀) z₀ :=
    h2.differentiableAt.hasDerivAt.comp z₀ h1.differentiableAt.hasDerivAt
  have hid : HasDerivAt (fun z => C.transfer (C.rev p) (C.transfer p z)) 1 z₀ :=
    (hasDerivAt_id z₀).congr_of_eventuallyEq hev
  have := hcomp.unique hid
  rw [h0, mul_zero] at this
  exact zero_ne_one this

end ClockFlowData

#print axioms ClockFlowData.transfer_analytic
#print axioms ClockFlowData.transfer_rev
#print axioms ClockFlowData.transfer_hasDerivAt_ne

end Hilbert16.BoxKernels
