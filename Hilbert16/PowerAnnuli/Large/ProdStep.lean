import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.Pending.InnerBallLipschitz
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.PowerAnnuli.Short.StepActual
import Hilbert16.PowerAnnuli.Short.StepFlow
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Steps of a normalized power passage with the product parameter

For a large coefficient `b` the steps of a passage are short and the product
`π = ℓ b` of the step length and the coefficient is the natural parameter: in
the normalized step time `τ ∈ [0, 1]` the state solves
`y_τ = π e^{ℓ τ + e y} F(O, X ⊙ e^{a ℓ τ + β y})`. When `π` is small and the
profiles keep a fixed room, this is a small scalar field on the tube
`|y| < 1`, real analytic in `(π, ℓ, X, O)` including `ℓ = 0`. After each step
`π ↦ π e^{ℓ + e δ}` and `X_j ↦ X_j e^{a_j ℓ + β_j δ}`; the chain of steps
reproduces actual passages.
Source: 10-terminal.tex:76-95, 519-530.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology NNReal

variable {r k : ℕ}

namespace StepData

variable (S : StepData r k)

/-- The step parameters with the coefficient slot cleared. -/
def zeroInc (q : ClockPar r k) : ClockPar r k := clockPar 0 (cpRatio q) (cpStart q) (cpOrd q)

theorem args_zeroInc (q : ClockPar r k) (τ y : ℝ) : S.args (zeroInc q) τ y = S.args q τ y := by
  unfold args prof; simp [zeroInc]

/-- Admitted product parameters: the ordinary block near a center with room,
a small product, and profiles with room. -/
def pparams : Set (ClockPar r k) :=
  {q | (∃ O ∈ S.ordSet, ‖cpOrd q - O‖ < S.radius / 2) ∧
    |cpInc q| * Real.exp (2 * |cpRatio q| + 2 * |S.e|) * S.field.bound < 1 / 2 ∧
    ∀ j, |cpStart q j| * Real.exp (2 * |S.a j| * |cpRatio q| + 2 * |S.β j|) < S.radius / 2}

theorem zeroInc_params {q : ClockPar r k} (hq : q ∈ S.pparams) : zeroInc q ∈ S.params := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [zeroInc] using hq.1
  · simp [zeroInc]
  · simpa [zeroInc] using hq.2.2

/-- The normalized step field with the product parameter. -/
def pfieldFn (w : ClockPar r k × ℝ × ℝ) : ℝ :=
  cpInc w.1 * Real.exp (cpRatio w.1 * w.2.1 + S.e * w.2.2) *
    S.field.realValue (S.args w.1 w.2.1 w.2.2)

theorem pparams_open : IsOpen S.pparams := by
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
  have h2 : IsOpen {q : ClockPar r k | |cpInc q| *
      Real.exp (2 * |cpRatio q| + 2 * |S.e|) * S.field.bound < 1 / 2} := by
    apply isOpen_lt _ continuous_const
    have hc1 : Continuous (fun q : ClockPar r k => cpRatio q) := continuous_apply _
    have hc2 : Continuous (fun q : ClockPar r k => cpInc q) := continuous_apply _
    fun_prop
  have h3 : IsOpen {q : ClockPar r k | ∀ j, |cpStart q j| *
      Real.exp (2 * |S.a j| * |cpRatio q| + 2 * |S.β j|) < S.radius / 2} := by
    have : {q : ClockPar r k | ∀ j, |cpStart q j| *
        Real.exp (2 * |S.a j| * |cpRatio q| + 2 * |S.β j|) < S.radius / 2} =
        ⋂ j, {q | |cpStart q j| * Real.exp (2 * |S.a j| * |cpRatio q| + 2 * |S.β j|) <
          S.radius / 2} := by
      ext q; simp
    rw [this]
    have hc1 : Continuous (fun q : ClockPar r k => cpRatio q) := continuous_apply _
    exact isOpen_iInter_of_finite fun j => isOpen_lt (by have := hc3 j; fun_prop) continuous_const
  exact h1.inter (h2.inter h3)

theorem pargs_domain {q : ClockPar r k} (hq : q ∈ S.pparams) {τ y : ℝ} (hτ : |τ| ≤ 2)
    (hy : |y| ≤ 2) : complexify (S.args q τ y) ∈ S.field.domain := by
  rw [← S.args_zeroInc]
  exact S.args_domain (S.zeroInc_params hq) hτ hy

theorem pfieldFn_analytic : AnalyticOnNhd ℝ S.pfieldFn
    {w | w.1 ∈ S.pparams ∧ w.2.1 ∈ Ioo (-1 : ℝ) (1 + 1) ∧ |w.2.2 - 0| < 1} := by
  intro w hw
  have hτ : |w.2.1| ≤ 2 := abs_le.mpr ⟨by linarith [hw.2.1.1], by linarith [hw.2.1.2]⟩
  have hy : |w.2.2| ≤ 2 := by have := hw.2.2; rw [sub_zero] at this; linarith
  have hdom := S.pargs_domain hw.1 hτ hy
  have hG := bounded_field_real_analytic S.field _ hdom
  have h1 : AnalyticAt ℝ (fun w : ClockPar r k × ℝ × ℝ => cpInc w.1) w :=
    (cpInc_analytic _).comp analyticAt_fst
  have h2 : AnalyticAt ℝ (fun w : ClockPar r k × ℝ × ℝ =>
      Real.exp (cpRatio w.1 * w.2.1 + S.e * w.2.2)) w :=
    analyticAt_rexp.comp ((((cpRatio_analytic _).comp analyticAt_fst).mul
      (analyticAt_fst.comp analyticAt_snd)).add (analyticAt_const.mul
        (analyticAt_snd.comp analyticAt_snd)))
  exact (h1.mul h2).mul (AnalyticAt.comp (g := S.field.realValue) hG (S.args_analytic w))

theorem pcoef_bound {q : ClockPar r k} (hq : q ∈ S.pparams) {τ y : ℝ} (hτ : |τ| ≤ 2)
    (hy : |y| ≤ 1) :
    |cpInc q * Real.exp (cpRatio q * τ + S.e * y)| * S.field.bound * Real.exp |S.e| ≤ 1 / 2 := by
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
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |cpInc q| * Real.exp (cpRatio q * τ + S.e * y) * S.field.bound * Real.exp |S.e|
      = |cpInc q| * (Real.exp (cpRatio q * τ + S.e * y) * Real.exp |S.e|) * S.field.bound := by
        ring
    _ ≤ |cpInc q| * Real.exp (2 * |cpRatio q| + 2 * |S.e|) * S.field.bound := by gcongr
    _ ≤ 1 / 2 := h.le

theorem pfieldFn_bounded {q : ClockPar r k} (hq : q ∈ S.pparams) {τ : ℝ}
    (hτ : τ ∈ Ioo (-1 : ℝ) (1 + 1)) {y : ℝ} (hy : |y - 0| < 1) :
    |S.pfieldFn (q, τ, y)| ≤ 1 / 2 := by
  have hτ' : |τ| ≤ 2 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  rw [sub_zero] at hy
  have hdom := S.pargs_domain hq (y := y) hτ' (by linarith)
  have hG := S.realValue_abs_le hdom
  have hc := S.pcoef_bound hq hτ' hy.le
  have hE1 : 1 ≤ Real.exp |S.e| := Real.one_le_exp (abs_nonneg _)
  show |cpInc q * Real.exp (cpRatio q * τ + S.e * y) *
    S.field.realValue (S.args q τ y)| ≤ 1 / 2
  rw [abs_mul]
  calc |cpInc q * Real.exp (cpRatio q * τ + S.e * y)| *
        |S.field.realValue (S.args q τ y)|
      ≤ |cpInc q * Real.exp (cpRatio q * τ + S.e * y)| * S.field.bound :=
        mul_le_mul_of_nonneg_left hG (abs_nonneg _)
    _ ≤ |cpInc q * Real.exp (cpRatio q * τ + S.e * y)| * S.field.bound * Real.exp |S.e| :=
        le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) S.field.bound_positive.le) hE1
    _ ≤ 1 / 2 := hc

theorem pfieldFn_lipschitz {q : ClockPar r k} (hq : q ∈ S.pparams) {τ : ℝ}
    (hτ : τ ∈ Ioo (-1 : ℝ) (1 + 1)) {y₁ y₂ : ℝ} (h₁ : |y₁ - 0| < 1) (h₂ : |y₂ - 0| < 1) :
    |S.pfieldFn (q, τ, y₁) - S.pfieldFn (q, τ, y₂)| ≤ S.lipConst * |y₁ - y₂| := by
  rw [sub_zero] at h₁ h₂
  have hτ' : |τ| ≤ 2 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hq0 := S.zeroInc_params hq
  obtain ⟨O, hOs, hO⟩ := hq0.1
  have hr := S.radius_pos
  have hB := S.field.bound_positive
  have hm₁ := S.args_mem hq0 hO hτ' (by linarith : |y₁| ≤ 2)
  have hm₂ := S.args_mem hq0 hO hτ' (by linarith : |y₂| ≤ 2)
  rw [S.args_zeroInc] at hm₁ hm₂
  have hdiff : DifferentiableOn ℂ S.field.value (ball (cellCenter (r := r) O) (2 * S.radius)) :=
    fun x hx => (S.field.analytic x (S.room O hOs hx)).differentiableAt.differentiableWithinAt
  have hbd : ∀ x ∈ ball (cellCenter (r := r) O) (2 * S.radius), ‖S.field.value x‖ ≤
      S.field.bound := fun x hx => S.field.bounded x (S.room O hOs hx)
  have hL := lipschitz_on_inner_ball (by linarith : S.radius < 2 * S.radius) hdiff hbd hm₁ hm₂
  have hn := S.args_sub_norm_le hq0 hτ' h₁.le h₂.le
  rw [S.args_zeroInc, S.args_zeroInc] at hn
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
  have hG₂ := S.realValue_abs_le (S.pargs_domain hq hτ' (by linarith : |y₂| ≤ 2))
  set κ := cpInc q * Real.exp (cpRatio q * τ) with hκ
  have hsplit : ∀ y, S.pfieldFn (q, τ, y) =
      κ * (Real.exp (S.e * y) * S.field.realValue (S.args q τ y)) := by
    intro y
    simp only [pfieldFn, hκ, Real.exp_add]; ring
  rw [hsplit, hsplit]
  have hey : |S.e * y₁ - S.e * y₂| = |S.e| * |y₁ - y₂| := by rw [← mul_sub, abs_mul]
  have he1 : S.e * y₁ ≤ |S.e| := by
    have : |S.e * y₁| ≤ |S.e| * 1 := by rw [abs_mul]; gcongr
    linarith [le_abs_self (S.e * y₁)]
  have he2 : S.e * y₂ ≤ |S.e| := by
    have : |S.e * y₂| ≤ |S.e| * 1 := by rw [abs_mul]; gcongr
    linarith [le_abs_self (S.e * y₂)]
  have hE := abs_exp_sub_exp_le he1 he2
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
    have hk1 : |κ| * Real.exp (S.e * 0) =
        |cpInc q * Real.exp (cpRatio q * τ + S.e * 0)| := by
      simp [hκ]
    have hc0 := S.pcoef_bound hq hτ' (by norm_num : |(0 : ℝ)| ≤ 1)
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

/-- The product step family as a small scalar field on the tube `|y| < 1`. -/
def pflow : SmallFieldFlow (1 + 1 + r + k) where
  params := S.pparams
  params_open := S.pparams_open
  center := 0
  radius := 1
  slack := 1
  slack_pos := one_pos
  field := S.pfieldFn
  bound := ⟨1 / 2, by norm_num⟩
  lip := ⟨S.lipConst, S.lipConst_nonneg⟩
  analytic := S.pfieldFn_analytic
  bounded := fun _ hp _ hs _ hz => S.pfieldFn_bounded hp hs hz
  lipschitz := fun _ hp _ hs _ _ h₁ h₂ => S.pfieldFn_lipschitz hp hs h₁ h₂

/-- The displacement of one product step from the normalized start state zero. -/
def pstep (q : ClockPar r k) : ℝ := S.pflow.transfer (q, 0)

theorem pmem_inputs {q : ClockPar r k} (hq : q ∈ S.pparams) :
    (q, (0 : ℝ)) ∈ S.pflow.inputs := by
  refine ⟨hq, ?_⟩
  show |(0 : ℝ) - 0| + (1 / 2 : ℝ) < 1
  norm_num

theorem pstep_analytic : AnalyticOnNhd ℝ S.pstep S.pparams := by
  intro q hq
  exact AnalyticAt.comp (g := S.pflow.transfer) (S.pflow.transfer_analytic _ (S.pmem_inputs hq))
    (analyticAt_id.prod analyticAt_const)

/-- The product step parameters at the start of the next step. -/
def pnext (q : ClockPar r k) : ClockPar r k :=
  clockPar (cpInc q * Real.exp (cpRatio q + S.e * S.pstep q)) (cpRatio q)
    (fun j => cpStart q j * Real.exp (S.a j * cpRatio q + S.β j * S.pstep q)) (cpOrd q)

/-- The product step parameters of the successive steps. -/
def pseq (q : ClockPar r k) : ℕ → ClockPar r k
  | 0 => q
  | i + 1 => S.pnext (pseq q i)

/-- The total displacement of the first `n` product steps. -/
def ptotal (n : ℕ) (q : ClockPar r k) : ℝ := ∑ i ∈ Finset.range n, S.pstep (S.pseq q i)

/-- Chains whose first `n` product steps are admitted. -/
def pchainDom (n : ℕ) : Set (ClockPar r k) := {q | ∀ i < n, S.pseq q i ∈ S.pparams}

theorem pnext_analytic {q : ClockPar r k} (hq : q ∈ S.pparams) :
    AnalyticAt ℝ S.pnext q := by
  have hs := S.pstep_analytic q hq
  have hR := cpRatio_analytic (r := r) (k := k) q
  have hI := cpInc_analytic (r := r) (k := k) q
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun m => ?_) (fun l => ?_) idx
  · refine Fin.addCases (fun m => ?_) (fun j => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · have hm : m = 0 := Subsingleton.elim _ _
        subst hm
        simp only [pnext, clockPar, Fin.append_left]
        exact hI.mul (analyticAt_rexp.comp (hR.add (analyticAt_const.mul hs)))
      · have hm : m = 0 := Subsingleton.elim _ _
        subst hm
        simp only [pnext, clockPar, Fin.append_left, Fin.append_right]
        exact hR
    · simp only [pnext, clockPar, Fin.append_left, Fin.append_right]
      exact (cpStart_coord_analytic j q).mul (analyticAt_rexp.comp
        ((analyticAt_const.mul hR).add (analyticAt_const.mul hs)))
  · simp only [pnext, clockPar, Fin.append_right]
    exact cpOrd_coord_analytic l q

theorem pseq_succ (q : ClockPar r k) (i : ℕ) : S.pseq q (i + 1) = S.pnext (S.pseq q i) := rfl

theorem pseq_analytic : ∀ (i : ℕ) (q : ClockPar r k), (∀ j < i, S.pseq q j ∈ S.pparams) →
    AnalyticAt ℝ (fun q => S.pseq q i) q
  | 0, q, _ => analyticAt_id
  | i + 1, q, h => by
    have ih := pseq_analytic i q fun j hj => h j (by omega)
    have hn := S.pnext_analytic (h i (by omega))
    exact AnalyticAt.comp (g := S.pnext) hn ih

theorem pchainDom_open : ∀ n, IsOpen (S.pchainDom n)
  | 0 => by
    have : S.pchainDom 0 = univ := by ext q; simp [pchainDom]
    rw [this]; exact isOpen_univ
  | n + 1 => by
    have ih := pchainDom_open n
    have hc : ContinuousOn (fun q => S.pseq q n) (S.pchainDom n) := fun q hq =>
      (S.pseq_analytic n q hq).continuousAt.continuousWithinAt
    have h := hc.isOpen_inter_preimage ih S.pparams_open
    convert h using 1
    ext q
    simp only [pchainDom, mem_setOf_eq, mem_inter_iff, mem_preimage]
    constructor
    · intro hq; exact ⟨fun i hi => hq i (by omega), hq n (by omega)⟩
    · intro hq i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
      · exact hq.1 i h'
      · rw [h']; exact hq.2

theorem ptotal_analytic (n : ℕ) : AnalyticOnNhd ℝ (S.ptotal n) (S.pchainDom n) := by
  intro q hq
  unfold ptotal
  have : ∀ i ∈ Finset.range n, AnalyticAt ℝ (fun q => S.pstep (S.pseq q i)) q := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact AnalyticAt.comp (g := S.pstep) (S.pstep_analytic _ (hq i hi'))
      (S.pseq_analytic i q fun j hj => hq j (by omega))
  exact Finset.analyticAt_fun_sum _ this

theorem ptotal_succ (n : ℕ) (q : ClockPar r k) :
    S.ptotal (n + 1) q = S.ptotal n q + S.pstep (S.pseq q n) := by
  simp [ptotal, Finset.sum_range_succ]

theorem pseq_ratio_ord (q : ClockPar r k) : ∀ i, cpRatio (S.pseq q i) = cpRatio q ∧
    cpOrd (S.pseq q i) = cpOrd q
  | 0 => ⟨rfl, rfl⟩
  | i + 1 => by
    obtain ⟨h1, h2⟩ := pseq_ratio_ord q i
    rw [S.pseq_succ]
    simp only [pnext, cpRatio_clockPar, cpOrd_clockPar]
    exact ⟨h1, h2⟩

/-- Step parameters with the coefficient replaced by the product with the
step length. -/
def scaleInc (q : ClockPar r k) : ClockPar r k :=
  clockPar (cpRatio q * cpInc q) (cpRatio q) (cpStart q) (cpOrd q)

/-- The actual product step parameters at the start of step `i`. -/
def pactualStep (n : ℕ) (b ℓ : ℝ) (c : Space r) (O : Space k) (y : ℝ → ℝ) (i : ℕ) :
    ClockPar r k :=
  scaleInc (S.actualStep n b ℓ c O y i)

theorem pactualStep_zero (n : ℕ) (b ℓ : ℝ) (c : Space r) (O : Space k) (y : ℝ → ℝ)
    (hy0 : y 0 = 0) : S.pactualStep n b ℓ c O y 0 = clockPar (ℓ / n * b) (ℓ / n) c O := by
  simp [pactualStep, scaleInc, actualStep, hy0]

theorem pfieldFn_scaleInc (q : ClockPar r k) (τ z : ℝ) :
    S.pfieldFn (scaleInc q, τ, z) = S.fieldFn (q, τ, z) := by
  have ha : S.args (scaleInc q) τ z = S.args q τ z := by unfold args prof; simp [scaleInc]
  simp only [pfieldFn, fieldFn, ha]
  simp [scaleInc]

theorem pnext_actualStep (n : ℕ) (b ℓ : ℝ) (c : Space r) (O : Space k) (y : ℝ → ℝ) (i : ℕ)
    (hstep : y ((i + 1 : ℕ) * ℓ / n) =
      y (i * ℓ / n) + S.pstep (S.pactualStep n b ℓ c O y i)) :
    S.pnext (S.pactualStep n b ℓ c O y i) = S.pactualStep n b ℓ c O y (i + 1) := by
  have hs : S.pstep (S.pactualStep n b ℓ c O y i) =
      y ((i + 1 : ℕ) * ℓ / n) - y (i * ℓ / n) := by linarith
  unfold pnext
  rw [hs]
  simp only [pactualStep, scaleInc, cpInc_clockPar, cpRatio_clockPar, cpStart_clockPar,
    cpOrd_clockPar, cpInc_actualStep, cpRatio_actualStep, cpStart_actualStep, cpOrd_actualStep]
  congr 1
  · rw [mul_assoc, mul_assoc, ← Real.exp_add]
    congr 3
    push_cast
    ring
  · funext j
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-- The chain of product steps reproduces an actual normalized passage. -/
theorem pchain_actual (n : ℕ) (hn : 0 < n) (b ℓ : ℝ) (c : Space r) (O : Space k)
    (y : ℝ → ℝ) (hy0 : y 0 = 0)
    (hy : ∀ s ∈ uIcc 0 ℓ, HasDerivAt y (S.passField b c O s (y s)) s)
    (hpar : ∀ i < n, S.pseq (clockPar (ℓ / n * b) (ℓ / n) c O) i =
      S.pactualStep n b ℓ c O y i → S.pactualStep n b ℓ c O y i ∈ S.pparams) :
    ∀ i ≤ n, S.pseq (clockPar (ℓ / n * b) (ℓ / n) c O) i = S.pactualStep n b ℓ c O y i ∧
      S.ptotal i (clockPar (ℓ / n * b) (ℓ / n) c O) = y (i * ℓ / n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨(S.pactualStep_zero n b ℓ c O y hy0).symm, ?_⟩
    simp [ptotal, hy0]
  | succ i ih =>
    intro hi
    obtain ⟨hseq, htot⟩ := ih (by omega)
    have hpi := hpar i (by omega) hseq
    set q := S.pactualStep n b ℓ c O y i with hq
    set z : ℝ → ℝ := fun τ => y ((i + τ) * ℓ / n) - y (i * ℓ / n) with hz
    have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, (i + τ) * ℓ / n ∈ uIcc 0 ℓ := by
      intro τ hτ
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have h0 : 0 ≤ (i + τ) / n := div_nonneg (by linarith [hτ.1]) hnR.le
      have h1 : (i + τ) / n ≤ 1 := by
        rw [div_le_one hnR]
        have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
        linarith [hτ.2]
      have he : (i + τ) * ℓ / n = (i + τ) / n * ℓ := by ring
      rw [he]
      rcases le_total 0 ℓ with hl | hl
      · rw [uIcc_of_le hl]
        exact ⟨mul_nonneg h0 hl, by nlinarith⟩
      · rw [uIcc_of_ge hl]
        exact ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos h0 hl⟩
    have hzd : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt z (S.pfieldFn (q, τ, z τ)) τ := by
      intro τ hτ
      have hd := hy _ (hmem τ hτ)
      have hlin : HasDerivAt (fun τ : ℝ => (i + τ) * ℓ / n) (ℓ / n) τ := by
        have h := (((hasDerivAt_id' τ).const_add (i : ℝ)).mul_const ℓ).div_const (n : ℝ)
        simpa using h
      have hc := (hd.comp τ hlin).sub_const (y (i * ℓ / n))
      have hzτ : y (i * ℓ / n) + z τ = y ((i + τ) * ℓ / n) := by simp [hz]
      have hval : S.pfieldFn (q, τ, z τ) =
          S.passField b c O ((i + τ) * ℓ / n) (y ((i + τ) * ℓ / n)) * (ℓ / n) := by
        rw [hq, pactualStep, S.pfieldFn_scaleInc, S.fieldFn_actualStep, hzτ]; ring
      rw [hval]
      exact hc
    have hzc : ContinuousOn z (Icc 0 1) := fun τ hτ =>
      (hzd τ hτ).continuousAt.continuousWithinAt
    have hz0 : z 0 = 0 := by simp [hz]
    have hu := S.pflow.actual_unique (S.pmem_inputs hpi) z hz0 (fun τ hτ _ => hzd τ hτ) hzc
    have h1 := hu (right_mem_Icc.mpr zero_le_one)
    have hstep : y ((i + 1 : ℕ) * ℓ / n) = y (i * ℓ / n) + S.pstep q := by
      have : z 1 = S.pstep q := h1
      simp only [hz] at this
      push_cast
      linarith
    refine ⟨?_, ?_⟩
    · rw [S.pseq_succ, hseq]
      exact S.pnext_actualStep n b ℓ c O y i hstep
    · rw [S.ptotal_succ, htot, hseq, hstep]

end StepData

end Hilbert16.PowerAnnuli
