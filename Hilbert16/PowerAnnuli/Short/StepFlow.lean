import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.Pending.InnerBallLipschitz
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.MixedField
/-!
# One step of a normalized power passage

The state of an annulus with time power one, normalized at the start of a
step, solves in the normalized step time `τ ∈ [0, 1]`
`y_τ = ℓ b e^{ℓ τ + e y} F(O, X ⊙ e^{a ℓ τ + β y})`, where `ℓ` is the
logarithmic clock length of the step, `b` the coefficient and `X` the profiles
at the start of the step, `O` the ordinary block, `e = m - 1` and `a, β` the
time and state powers of the profiles. When `ℓ b` is small and the profiles
keep a fixed room, this is a small scalar field on the state tube `|y| < 1`;
its transfer is real analytic in the step parameters.
Source: 10-terminal.tex:76-95, 160-194.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology NNReal

variable {r k : ℕ}

/-- The data of a normalized power-passage family: the bounded factor, a set
of real ordinary centers with doubled room, the state exponent `e = m - 1` and
the profile powers. -/
structure StepData (r k : ℕ) where
  field : BoundedAnalyticField (k + r + 1)
  radius : ℝ
  radius_pos : 0 < radius
  ordSet : Set (Space k)
  room : ∀ O ∈ ordSet, ball (cellCenter (r := r) O) (2 * radius) ⊆ field.domain
  e : ℝ
  a : Fin r → ℝ
  β : Fin r → ℝ

namespace StepData

variable (S : StepData r k)

/-- The profiles along a step, at normalized time `τ` and state `y`. -/
def prof (q : ClockPar r k) (τ y : ℝ) : Space r :=
  fun j => cpStart q j * Real.exp (S.a j * cpRatio q * τ + S.β j * y)

/-- The factor arguments along a step. -/
def args (q : ClockPar r k) (τ y : ℝ) : Space (k + r + 1) :=
  Fin.append (Fin.append (cpOrd q) (S.prof q τ y)) (fun _ : Fin 1 => (0 : ℝ))

/-- The sum of the absolute state powers. -/
def βsum : ℝ := ∑ j, |S.β j|

theorem βsum_nonneg : 0 ≤ S.βsum := Finset.sum_nonneg fun j _ => abs_nonneg _

theorem abs_β_le (j : Fin r) : |S.β j| ≤ S.βsum :=
  Finset.single_le_sum (f := fun j => |S.β j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)

/-- Admitted step parameters: the ordinary block near a center with room, a
small coefficient times length, and profiles with room. -/
def params : Set (ClockPar r k) :=
  {q | (∃ O ∈ S.ordSet, ‖cpOrd q - O‖ < S.radius / 2) ∧
    |cpRatio q| * |cpInc q| * Real.exp (2 * |cpRatio q| + 2 * |S.e|) * S.field.bound < 1 / 2 ∧
    ∀ j, |cpStart q j| * Real.exp (2 * |S.a j| * |cpRatio q| + 2 * |S.β j|) < S.radius / 2}

/-- The normalized step field. -/
def fieldFn (w : ClockPar r k × ℝ × ℝ) : ℝ :=
  cpRatio w.1 * cpInc w.1 * Real.exp (cpRatio w.1 * w.2.1 + S.e * w.2.2) *
    S.field.realValue (S.args w.1 w.2.1 w.2.2)

theorem params_open : IsOpen S.params := by
  have hc1 : Continuous (fun q : ClockPar r k => cpRatio q) := continuous_apply _
  have hc2 : Continuous (fun q : ClockPar r k => cpInc q) := continuous_apply _
  have hc3 : ∀ j, Continuous (fun q : ClockPar r k => cpStart q j) := fun j => continuous_apply _
  have hc4 : Continuous (fun q : ClockPar r k => cpOrd q) :=
    continuous_pi fun l => continuous_apply _
  have h1 : IsOpen {q : ClockPar r k | ∃ O ∈ S.ordSet, ‖cpOrd q - O‖ < S.radius / 2} := by
    have : {q : ClockPar r k | ∃ O ∈ S.ordSet, ‖cpOrd q - O‖ < S.radius / 2} =
        ⋃ O ∈ S.ordSet, {q | ‖cpOrd q - O‖ < S.radius / 2} := by
      ext q; simp
    rw [this]
    exact isOpen_biUnion fun O _ =>
      isOpen_lt ((hc4.sub continuous_const).norm) continuous_const
  have h2 : IsOpen {q : ClockPar r k | |cpRatio q| * |cpInc q| *
      Real.exp (2 * |cpRatio q| + 2 * |S.e|) * S.field.bound < 1 / 2} := by
    apply isOpen_lt _ continuous_const
    fun_prop
  have h3 : IsOpen {q : ClockPar r k | ∀ j, |cpStart q j| *
      Real.exp (2 * |S.a j| * |cpRatio q| + 2 * |S.β j|) < S.radius / 2} := by
    have : {q : ClockPar r k | ∀ j, |cpStart q j| *
        Real.exp (2 * |S.a j| * |cpRatio q| + 2 * |S.β j|) < S.radius / 2} =
        ⋂ j, {q | |cpStart q j| * Real.exp (2 * |S.a j| * |cpRatio q| + 2 * |S.β j|) <
          S.radius / 2} := by
      ext q; simp
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (by have := hc3 j; fun_prop) continuous_const
  exact h1.inter (h2.inter h3)

/-- The profiles keep half the room for `|τ| ≤ 2`, `|y| ≤ 2`. -/
theorem prof_abs_lt {q : ClockPar r k} (hq : q ∈ S.params) {τ y : ℝ} (hτ : |τ| ≤ 2)
    (hy : |y| ≤ 2) (j : Fin r) : |S.prof q τ y j| < S.radius / 2 := by
  have h := hq.2.2 j
  have hexp : Real.exp (S.a j * cpRatio q * τ + S.β j * y) ≤
      Real.exp (2 * |S.a j| * |cpRatio q| + 2 * |S.β j|) := by
    apply Real.exp_le_exp.mpr
    have e1 : S.a j * cpRatio q * τ ≤ 2 * |S.a j| * |cpRatio q| := by
      have h1 : |S.a j * cpRatio q * τ| ≤ |S.a j| * |cpRatio q| * 2 := by
        rw [abs_mul, abs_mul]; gcongr
      linarith [le_abs_self (S.a j * cpRatio q * τ)]
    have e2 : S.β j * y ≤ 2 * |S.β j| := by
      have h1 : |S.β j * y| ≤ |S.β j| * 2 := by rw [abs_mul]; gcongr
      linarith [le_abs_self (S.β j * y)]
    linarith
  simp only [prof]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |cpStart q j| * Real.exp (S.a j * cpRatio q * τ + S.β j * y)
      ≤ |cpStart q j| * Real.exp (2 * |S.a j| * |cpRatio q| + 2 * |S.β j|) :=
        mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
    _ < S.radius / 2 := h

/-- The factor arguments lie in the room ball of a center. -/
theorem args_mem {q : ClockPar r k} (hq : q ∈ S.params) {O : Space k}
    (hO : ‖cpOrd q - O‖ < S.radius / 2) {τ y : ℝ} (hτ : |τ| ≤ 2) (hy : |y| ≤ 2) :
    complexify (S.args q τ y) ∈ ball (cellCenter (r := r) O) S.radius := by
  have hr := S.radius_pos
  rw [mem_ball, dist_eq_norm]
  have hlt : ‖complexify (S.args q τ y) - cellCenter (r := r) O‖ ≤ S.radius / 2 ∨
      ‖complexify (S.args q τ y) - cellCenter (r := r) O‖ < S.radius := by
    right
    rw [pi_norm_lt_iff hr]
    intro i
    refine Fin.addCases (fun m => ?_) (fun m => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
      · simp only [args, cellCenter, complexify, Pi.sub_apply, Fin.append_left]
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have := norm_le_pi_norm (cpOrd q - O) l
        rw [Real.norm_eq_abs] at this
        simp only [Pi.sub_apply] at this
        linarith
      · simp only [args, cellCenter, complexify, Pi.sub_apply, Fin.append_left, Fin.append_right,
          Pi.zero_apply, Complex.ofReal_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs]
        linarith [S.prof_abs_lt hq hτ hy j]
    · simp only [args, cellCenter, complexify, Pi.sub_apply, Fin.append_right, sub_self,
        norm_zero]
      exact hr
  rcases hlt with h | h
  · linarith
  · exact h

theorem args_domain {q : ClockPar r k} (hq : q ∈ S.params) {τ y : ℝ} (hτ : |τ| ≤ 2)
    (hy : |y| ≤ 2) : complexify (S.args q τ y) ∈ S.field.domain := by
  obtain ⟨O, hOs, hO⟩ := hq.1
  apply S.room O hOs
  exact ball_subset_ball (by linarith [S.radius_pos]) (S.args_mem hq hO hτ hy)

theorem realValue_abs_le {x : Space (k + r + 1)} (hx : complexify x ∈ S.field.domain) :
    |S.field.realValue x| ≤ S.field.bound := by
  have h := S.field.bounded _ hx
  calc |S.field.realValue x| = |(S.field.value (fun j => (x j : ℂ))).re| := rfl
    _ ≤ ‖S.field.value (fun j => (x j : ℂ))‖ := Complex.abs_re_le_norm _
    _ ≤ S.field.bound := h

/-- The exponential is Lipschitz with constant `e^M` on `[-M, M]`. -/
theorem abs_exp_sub_exp_le {u v M : ℝ} (hu : u ≤ M) (hv : v ≤ M) :
    |Real.exp u - Real.exp v| ≤ Real.exp M * |u - v| := by
  rcases le_total v u with h | h
  · have h1 : v - u + 1 ≤ Real.exp (v - u) := Real.add_one_le_exp _
    have h2 : Real.exp u - Real.exp v = Real.exp u * (1 - Real.exp (v - u)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
    rw [abs_of_nonneg (by linarith [Real.exp_le_exp.mpr h]), abs_of_nonneg (by linarith), h2]
    calc Real.exp u * (1 - Real.exp (v - u)) ≤ Real.exp u * (u - v) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ Real.exp M * (u - v) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) (by linarith)
  · have h1 : u - v + 1 ≤ Real.exp (u - v) := Real.add_one_le_exp _
    have h2 : Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
    rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg (by linarith [Real.exp_le_exp.mpr h]),
      abs_of_nonneg (by linarith), h2]
    calc Real.exp v * (1 - Real.exp (u - v)) ≤ Real.exp v * (v - u) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ Real.exp M * (v - u) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv) (by linarith)

theorem prof_sub_abs_le {q : ClockPar r k} (hq : q ∈ S.params) {τ y₁ y₂ : ℝ} (hτ : |τ| ≤ 2)
    (hy₁ : |y₁| ≤ 1) (hy₂ : |y₂| ≤ 1) (j : Fin r) :
    |S.prof q τ y₁ j - S.prof q τ y₂ j| ≤ S.radius / 2 * S.βsum * |y₁ - y₂| := by
  have h := hq.2.2 j
  have hb1 : S.β j * y₁ ≤ |S.β j| := by
    have : |S.β j * y₁| ≤ |S.β j| * 1 := by rw [abs_mul]; gcongr
    linarith [le_abs_self (S.β j * y₁)]
  have hb2 : S.β j * y₂ ≤ |S.β j| := by
    have : |S.β j * y₂| ≤ |S.β j| * 1 := by rw [abs_mul]; gcongr
    linarith [le_abs_self (S.β j * y₂)]
  have hE := abs_exp_sub_exp_le hb1 hb2
  have ha : S.a j * cpRatio q * τ ≤ 2 * |S.a j| * |cpRatio q| := by
    have h1 : |S.a j * cpRatio q * τ| ≤ |S.a j| * |cpRatio q| * 2 := by
      rw [abs_mul, abs_mul]; gcongr
    linarith [le_abs_self (S.a j * cpRatio q * τ)]
  have hsplit : S.prof q τ y₁ j - S.prof q τ y₂ j = cpStart q j *
      Real.exp (S.a j * cpRatio q * τ) * (Real.exp (S.β j * y₁) - Real.exp (S.β j * y₂)) := by
    simp only [prof, Real.exp_add]; ring
  rw [hsplit, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hS : |cpStart q j| * Real.exp (S.a j * cpRatio q * τ) * Real.exp |S.β j| ≤
      S.radius / 2 := by
    have : Real.exp (S.a j * cpRatio q * τ) * Real.exp |S.β j| ≤
        Real.exp (2 * |S.a j| * |cpRatio q| + 2 * |S.β j|) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith [abs_nonneg (S.β j)]
    calc |cpStart q j| * Real.exp (S.a j * cpRatio q * τ) * Real.exp |S.β j|
        = |cpStart q j| * (Real.exp (S.a j * cpRatio q * τ) * Real.exp |S.β j|) := by ring
      _ ≤ |cpStart q j| * Real.exp (2 * |S.a j| * |cpRatio q| + 2 * |S.β j|) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ ≤ S.radius / 2 := h.le
  have hβ : |S.β j * y₁ - S.β j * y₂| ≤ S.βsum * |y₁ - y₂| := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (S.abs_β_le j) (abs_nonneg _)
  calc |cpStart q j| * Real.exp (S.a j * cpRatio q * τ) *
        |Real.exp (S.β j * y₁) - Real.exp (S.β j * y₂)|
      ≤ |cpStart q j| * Real.exp (S.a j * cpRatio q * τ) *
          (Real.exp |S.β j| * |S.β j * y₁ - S.β j * y₂|) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = |cpStart q j| * Real.exp (S.a j * cpRatio q * τ) * Real.exp |S.β j| *
          |S.β j * y₁ - S.β j * y₂| := by ring
    _ ≤ S.radius / 2 * (S.βsum * |y₁ - y₂|) :=
        mul_le_mul hS hβ (abs_nonneg _) (by linarith [S.radius_pos])
    _ = S.radius / 2 * S.βsum * |y₁ - y₂| := by ring

theorem args_sub_norm_le {q : ClockPar r k} (hq : q ∈ S.params) {τ y₁ y₂ : ℝ} (hτ : |τ| ≤ 2)
    (hy₁ : |y₁| ≤ 1) (hy₂ : |y₂| ≤ 1) :
    ‖complexify (S.args q τ y₁) - complexify (S.args q τ y₂)‖ ≤
      S.radius / 2 * S.βsum * |y₁ - y₂| := by
  have h0 : 0 ≤ S.radius / 2 * S.βsum * |y₁ - y₂| := by
    have := S.βsum_nonneg; have := S.radius_pos; positivity
  apply (pi_norm_le_iff_of_nonneg h0).mpr
  intro i
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simpa [args, complexify, Fin.append_left] using h0
    · simp only [args, complexify, Pi.sub_apply, Fin.append_left, Fin.append_right]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact S.prof_sub_abs_le hq hτ hy₁ hy₂ j
  · simpa [args, complexify, Fin.append_right] using h0

theorem args_analytic (w : ClockPar r k × ℝ × ℝ) :
    AnalyticAt ℝ (fun w : ClockPar r k × ℝ × ℝ => S.args w.1 w.2.1 w.2.2) w := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp only [args, Fin.append_left]
      exact (cpOrd_coord_analytic l _).comp analyticAt_fst
    · simp only [args, Fin.append_left, Fin.append_right, prof]
      refine ((cpStart_coord_analytic j _).comp analyticAt_fst).mul ?_
      apply analyticAt_rexp.comp
      exact ((analyticAt_const.mul ((cpRatio_analytic _).comp analyticAt_fst)).mul
        (analyticAt_fst.comp analyticAt_snd)).add
        (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd))
  · simp only [args, Fin.append_right]
    exact analyticAt_const

theorem fieldFn_analytic : AnalyticOnNhd ℝ S.fieldFn
    {w | w.1 ∈ S.params ∧ w.2.1 ∈ Ioo (-1 : ℝ) (1 + 1) ∧ |w.2.2 - 0| < 1} := by
  intro w hw
  have hτ : |w.2.1| ≤ 2 := abs_le.mpr ⟨by linarith [hw.2.1.1], by linarith [hw.2.1.2]⟩
  have hy : |w.2.2| ≤ 2 := by have := hw.2.2; rw [sub_zero] at this; linarith
  have hdom := S.args_domain hw.1 hτ hy
  have hG := bounded_field_real_analytic S.field _ hdom
  have h1 : AnalyticAt ℝ (fun w : ClockPar r k × ℝ × ℝ => cpRatio w.1 * cpInc w.1) w :=
    ((cpRatio_analytic _).comp analyticAt_fst).mul ((cpInc_analytic _).comp analyticAt_fst)
  have h2 : AnalyticAt ℝ (fun w : ClockPar r k × ℝ × ℝ =>
      Real.exp (cpRatio w.1 * w.2.1 + S.e * w.2.2)) w :=
    analyticAt_rexp.comp ((((cpRatio_analytic _).comp analyticAt_fst).mul
      (analyticAt_fst.comp analyticAt_snd)).add (analyticAt_const.mul
        (analyticAt_snd.comp analyticAt_snd)))
  exact (h1.mul h2).mul (AnalyticAt.comp (g := S.field.realValue) hG (S.args_analytic w))

theorem coef_bound {q : ClockPar r k} (hq : q ∈ S.params) {τ y : ℝ} (hτ : |τ| ≤ 2)
    (hy : |y| ≤ 1) :
    |cpRatio q * cpInc q * Real.exp (cpRatio q * τ + S.e * y)| * S.field.bound *
      Real.exp |S.e| ≤ 1 / 2 := by
  have h := hq.2.1
  have hE : Real.exp (cpRatio q * τ + S.e * y) * Real.exp |S.e| ≤
      Real.exp (2 * |cpRatio q| + 2 * |S.e|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e1 : cpRatio q * τ ≤ 2 * |cpRatio q| := by
      have : |cpRatio q * τ| ≤ |cpRatio q| * 2 := by rw [abs_mul]; gcongr
      linarith [le_abs_self (cpRatio q * τ)]
    have e2 : S.e * y ≤ |S.e| := by
      have : |S.e * y| ≤ |S.e| * 1 := by rw [abs_mul]; gcongr
      linarith [le_abs_self (S.e * y)]
    linarith
  have hB := S.field.bound_positive
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |cpRatio q| * |cpInc q| * Real.exp (cpRatio q * τ + S.e * y) * S.field.bound *
        Real.exp |S.e|
      = |cpRatio q| * |cpInc q| * (Real.exp (cpRatio q * τ + S.e * y) * Real.exp |S.e|) *
          S.field.bound := by ring
    _ ≤ |cpRatio q| * |cpInc q| * Real.exp (2 * |cpRatio q| + 2 * |S.e|) * S.field.bound := by
        gcongr
    _ ≤ 1 / 2 := h.le

theorem fieldFn_bounded {q : ClockPar r k} (hq : q ∈ S.params) {τ : ℝ}
    (hτ : τ ∈ Ioo (-1 : ℝ) (1 + 1)) {y : ℝ} (hy : |y - 0| < 1) :
    |S.fieldFn (q, τ, y)| ≤ 1 / 2 := by
  have hτ' : |τ| ≤ 2 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  rw [sub_zero] at hy
  have hdom := S.args_domain hq (y := y) hτ' (by linarith)
  have hG := S.realValue_abs_le hdom
  have hc := S.coef_bound hq hτ' hy.le
  have hE1 : 1 ≤ Real.exp |S.e| := Real.one_le_exp (abs_nonneg _)
  show |cpRatio q * cpInc q * Real.exp (cpRatio q * τ + S.e * y) *
    S.field.realValue (S.args q τ y)| ≤ 1 / 2
  rw [abs_mul]
  calc |cpRatio q * cpInc q * Real.exp (cpRatio q * τ + S.e * y)| *
        |S.field.realValue (S.args q τ y)|
      ≤ |cpRatio q * cpInc q * Real.exp (cpRatio q * τ + S.e * y)| * S.field.bound :=
        mul_le_mul_of_nonneg_left hG (abs_nonneg _)
    _ ≤ |cpRatio q * cpInc q * Real.exp (cpRatio q * τ + S.e * y)| * S.field.bound *
          Real.exp |S.e| :=
        le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) S.field.bound_positive.le) hE1
    _ ≤ 1 / 2 := hc

/-- The Lipschitz constant of the step field in the state. -/
def lipConst : ℝ := (2 * S.βsum + |S.e|) / 2

theorem lipConst_nonneg : 0 ≤ S.lipConst := by
  have := S.βsum_nonneg; unfold lipConst; positivity

theorem fieldFn_lipschitz {q : ClockPar r k} (hq : q ∈ S.params) {τ : ℝ}
    (hτ : τ ∈ Ioo (-1 : ℝ) (1 + 1)) {y₁ y₂ : ℝ} (h₁ : |y₁ - 0| < 1) (h₂ : |y₂ - 0| < 1) :
    |S.fieldFn (q, τ, y₁) - S.fieldFn (q, τ, y₂)| ≤ S.lipConst * |y₁ - y₂| := by
  rw [sub_zero] at h₁ h₂
  have hτ' : |τ| ≤ 2 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨O, hOs, hO⟩ := hq.1
  have hr := S.radius_pos
  have hB := S.field.bound_positive
  have hm₁ := S.args_mem hq hO hτ' (by linarith : |y₁| ≤ 2)
  have hm₂ := S.args_mem hq hO hτ' (by linarith : |y₂| ≤ 2)
  have hdiff : DifferentiableOn ℂ S.field.value (ball (cellCenter (r := r) O) (2 * S.radius)) :=
    fun x hx => (S.field.analytic x (S.room O hOs hx)).differentiableAt.differentiableWithinAt
  have hbd : ∀ x ∈ ball (cellCenter (r := r) O) (2 * S.radius), ‖S.field.value x‖ ≤
      S.field.bound := fun x hx => S.field.bounded x (S.room O hOs hx)
  have hL := lipschitz_on_inner_ball (by linarith : S.radius < 2 * S.radius) hdiff hbd hm₁ hm₂
  have hn := S.args_sub_norm_le hq hτ' h₁.le h₂.le
  have hre : |S.field.realValue (S.args q τ y₁) - S.field.realValue (S.args q τ y₂)| ≤
      2 * S.field.bound * S.βsum * |y₁ - y₂| := by
    have heq : S.field.realValue (S.args q τ y₁) - S.field.realValue (S.args q τ y₂) =
        (S.field.value (complexify (S.args q τ y₁)) -
          S.field.value (complexify (S.args q τ y₂))).re := by
      rw [Complex.sub_re]; rfl
    rw [heq]
    refine (Complex.abs_re_le_norm _).trans (hL.trans ?_)
    have hK : 4 * S.field.bound / (2 * S.radius - S.radius) = 4 * S.field.bound / S.radius := by
      ring_nf
    rw [hK]
    calc 4 * S.field.bound / S.radius *
          ‖complexify (S.args q τ y₁) - complexify (S.args q τ y₂)‖
        ≤ 4 * S.field.bound / S.radius * (S.radius / 2 * S.βsum * |y₁ - y₂|) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
      _ = 2 * S.field.bound * S.βsum * |y₁ - y₂| := by field_simp; ring
  have hdom₁ := S.args_domain hq hτ' (by linarith : |y₁| ≤ 2)
  have hG₂ := S.realValue_abs_le (S.args_domain hq hτ' (by linarith : |y₂| ≤ 2))
  set κ := cpRatio q * cpInc q * Real.exp (cpRatio q * τ) with hκ
  have hsplit : ∀ y, S.fieldFn (q, τ, y) =
      κ * (Real.exp (S.e * y) * S.field.realValue (S.args q τ y)) := by
    intro y
    simp only [fieldFn, hκ, Real.exp_add]; ring
  rw [hsplit, hsplit]
  have hey : |S.e * y₁ - S.e * y₂| = |S.e| * |y₁ - y₂| := by rw [← mul_sub, abs_mul]
  have he1 : S.e * y₁ ≤ |S.e| := by
    have : |S.e * y₁| ≤ |S.e| * 1 := by rw [abs_mul]; gcongr
    linarith [le_abs_self (S.e * y₁)]
  have he2 : S.e * y₂ ≤ |S.e| := by
    have : |S.e * y₂| ≤ |S.e| * 1 := by rw [abs_mul]; gcongr
    linarith [le_abs_self (S.e * y₂)]
  have hE := abs_exp_sub_exp_le he1 he2
  have hEy : Real.exp (S.e * y₁) ≤ Real.exp |S.e| := Real.exp_le_exp.mpr he1
  have hh : |Real.exp (S.e * y₁) * S.field.realValue (S.args q τ y₁) -
      Real.exp (S.e * y₂) * S.field.realValue (S.args q τ y₂)| ≤
      Real.exp |S.e| * S.field.bound * (2 * S.βsum + |S.e|) * |y₁ - y₂| := by
    have hsp : Real.exp (S.e * y₁) * S.field.realValue (S.args q τ y₁) -
        Real.exp (S.e * y₂) * S.field.realValue (S.args q τ y₂) =
        Real.exp (S.e * y₁) * (S.field.realValue (S.args q τ y₁) -
          S.field.realValue (S.args q τ y₂)) +
        (Real.exp (S.e * y₁) - Real.exp (S.e * y₂)) * S.field.realValue (S.args q τ y₂) := by
      ring
    rw [hsp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hβ := S.βsum_nonneg
    calc Real.exp (S.e * y₁) * |S.field.realValue (S.args q τ y₁) -
          S.field.realValue (S.args q τ y₂)| +
        |Real.exp (S.e * y₁) - Real.exp (S.e * y₂)| * |S.field.realValue (S.args q τ y₂)|
        ≤ Real.exp |S.e| * (2 * S.field.bound * S.βsum * |y₁ - y₂|) +
          (Real.exp |S.e| * (|S.e| * |y₁ - y₂|)) * S.field.bound := by
          gcongr
          · rw [← hey]; exact hE
      _ = Real.exp |S.e| * S.field.bound * (2 * S.βsum + |S.e|) * |y₁ - y₂| := by ring
  have hc' : |κ| * Real.exp |S.e| * S.field.bound ≤ 1 / 2 := by
    have hk1 : |κ| * Real.exp (S.e * 0) = |cpRatio q * cpInc q * Real.exp (cpRatio q * τ + S.e * 0)| := by
      simp [hκ]
    have hc0 := S.coef_bound hq hτ' (by norm_num : |(0 : ℝ)| ≤ 1)
    rw [← hk1] at hc0
    simp only [mul_zero, Real.exp_zero, mul_one] at hc0
    linarith
  rw [← mul_sub, abs_mul]
  calc |κ| * |Real.exp (S.e * y₁) * S.field.realValue (S.args q τ y₁) -
        Real.exp (S.e * y₂) * S.field.realValue (S.args q τ y₂)|
      ≤ |κ| * (Real.exp |S.e| * S.field.bound * (2 * S.βsum + |S.e|) * |y₁ - y₂|) :=
        mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    _ = (|κ| * Real.exp |S.e| * S.field.bound) * (2 * S.βsum + |S.e|) * |y₁ - y₂| := by ring
    _ ≤ (1 / 2) * (2 * S.βsum + |S.e|) * |y₁ - y₂| := by
        have := S.βsum_nonneg
        gcongr
    _ = S.lipConst * |y₁ - y₂| := by unfold lipConst; ring

/-- The step family as a small scalar field on the tube `|y| < 1`. -/
def flow : SmallFieldFlow (1 + 1 + r + k) where
  params := S.params
  params_open := S.params_open
  center := 0
  radius := 1
  slack := 1
  slack_pos := one_pos
  field := S.fieldFn
  bound := ⟨1 / 2, by norm_num⟩
  lip := ⟨S.lipConst, S.lipConst_nonneg⟩
  analytic := S.fieldFn_analytic
  bounded := fun _ hp _ hs _ hz => S.fieldFn_bounded hp hs hz
  lipschitz := fun _ hp _ hs _ _ h₁ h₂ => S.fieldFn_lipschitz hp hs h₁ h₂

/-- The displacement of one step from the normalized start state zero. -/
def step (q : ClockPar r k) : ℝ := S.flow.transfer (q, 0)

theorem mem_inputs {q : ClockPar r k} (hq : q ∈ S.params) : (q, (0 : ℝ)) ∈ S.flow.inputs := by
  refine ⟨hq, ?_⟩
  show |(0 : ℝ) - 0| + (1 / 2 : ℝ) < 1
  norm_num

theorem step_analytic : AnalyticOnNhd ℝ S.step S.params := by
  intro q hq
  exact AnalyticAt.comp (g := S.flow.transfer) (S.flow.transfer_analytic _ (S.mem_inputs hq))
    (analyticAt_id.prod analyticAt_const)

theorem step_abs_le {q : ClockPar r k} (hq : q ∈ S.params) : |S.step q| ≤ 1 / 2 := by
  have h := ((S.flow.passage_spec (S.mem_inputs hq)).2 1 (right_mem_Icc.mpr zero_le_one)).2
  have h2 : (S.flow.bound : ℝ) = 1 / 2 := rfl
  rw [h2, sub_zero] at h
  exact h

end StepData

end Hilbert16.PowerAnnuli
