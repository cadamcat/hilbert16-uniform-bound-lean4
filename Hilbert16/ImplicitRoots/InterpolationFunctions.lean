import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBump
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationCoefficients
import Hilbert16.ImplicitRoots.InterpolationTerms
import Hilbert16.ImplicitRoots.StripTanh
/-!
# The finite-bump interpolants

For fixed jet-matching coefficients and two real correction vectors, the
interpolant is the initial finite-bump formula plus the two correction basis
terms. It is holomorphic on the pole-free strip, real on the real line, and its
derivatives and deviations are bounded through the basis estimates.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Complex Set Filter Metric
open scoped Topology Real Nat
open Hilbert16.Blueprint

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

/-- The interpolant with arbitrary real correction vectors. -/
def iFun (D : OrdinaryInterpolationDatum Q) (c c₀ : ℝ) (coeff : ℕ → Space n) (ev od : Space n)
    (z : ℂ) : ComplexSpace n := fun j =>
  interpolationInitial D c c₀ coeff z j +
    (ev j : ℂ) * interpolationBasis c c₀ D.anchor (interpolationEven Q.lowerOrder) z +
    (od j : ℂ) * interpolationBasis c c₀ D.anchor (interpolationOdd Q.lowerOrder) z

/-- Its real restriction. -/
def iRef (D : OrdinaryInterpolationDatum Q) (c c₀ : ℝ) (coeff : ℕ → Space n) (ev od : Space n)
    (t : ℝ) : Space n := fun j =>
  b j + bumpR c₀ (t - D.anchor) * (D.jet 0 j - b j) +
    (∑ a ∈ Finset.range (Q.matchOrder + 1),
      if a = 0 then 0 else coeff a j * basisR c c₀ a (t - D.anchor)) +
    ev j * basisR c c₀ (interpolationEven Q.lowerOrder) (t - D.anchor) +
    od j * basisR c c₀ (interpolationOdd Q.lowerOrder) (t - D.anchor)

theorem iFun_zero (D : OrdinaryInterpolationDatum Q) (c c₀ : ℝ) (coeff : ℕ → Space n) (z : ℂ) :
    iFun D c c₀ coeff 0 0 z = interpolationInitial D c c₀ coeff z := by
  funext j; simp [iFun]

theorem iFun_ofReal (D : OrdinaryInterpolationDatum Q) (c c₀ : ℝ) (coeff : ℕ → Space n)
    (ev od : Space n) (t : ℝ) :
    iFun D c c₀ coeff ev od t = fun j => (iRef D c c₀ coeff ev od t j : ℂ) := by
  funext j
  simp only [iFun, iRef, interpolationInitial, interpolationBump_eq, interpolationBasis_eq,
    ← Complex.ofReal_sub, bumpC_ofReal, basisC_ofReal]
  push_cast
  congr 3
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-- The sum of the absolute sizes of all non-value coefficients. -/
def iSize (Q : OrdinaryInterpolationRequest n b) (coeff : ℕ → Space n) (ev od : Space n) : ℝ :=
  (∑ a ∈ Finset.range (Q.matchOrder + 1), ‖coeff a‖) + ‖ev‖ + ‖od‖

theorem iSize_nonneg (Q : OrdinaryInterpolationRequest n b) (coeff : ℕ → Space n)
    (ev od : Space n) : 0 ≤ iSize Q coeff ev od := by
  unfold iSize; positivity

section Analytic

variable (D : OrdinaryInterpolationDatum Q) {c c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c)
  (coeff : ℕ → Space n) (ev od : Space n)
include hc₀ hc

theorem iFun_analyticAt (j : Fin n) {z : ℂ} (hz : z ∈ poleFree c) :
    AnalyticAt ℂ (fun z => iFun D c c₀ coeff ev od z j) z := by
  have hb := bumpC_analyticOnNhd hc₀
  have hB := fun a => basisC_analyticOnNhd hc₀ hc a
  have hzb : z ∈ poleFree c₀ := poleFree_anti hc₀ hc hz
  simp only [iFun, interpolationInitial, interpolationBump_eq, interpolationBasis_eq]
  refine (((analyticAt_const.add (analyticAt_translate' hb D.anchor _ hzb)).add ?_).add
    (analyticAt_translate (hB _) D.anchor _ hz)).add (analyticAt_translate (hB _) D.anchor _ hz)
  refine Finset.analyticAt_fun_sum _ fun a _ => ?_
  by_cases ha : a = 0
  · simp only [ha, if_true]; exact analyticAt_const
  · simp only [ha, if_false]; exact analyticAt_translate (hB a) D.anchor _ hz

theorem iFun_analyticOnNhd (j : Fin n) :
    AnalyticOnNhd ℂ (fun z => iFun D c c₀ coeff ev od z j) (poleFree c) :=
  fun z hz => iFun_analyticAt D hc₀ hc coeff ev od j hz

/-- Positive derivatives of the interpolant. -/
theorem iteratedDeriv_iFun (j : Fin n) {k : ℕ} (hk : k ≠ 0) {z : ℂ} (hz : z ∈ poleFree c) :
    iteratedDeriv k (fun z => iFun D c c₀ coeff ev od z j) z =
      iteratedDeriv k (bumpC c₀) (z - D.anchor) * ((D.jet 0 j - b j : ℝ) : ℂ) +
      (∑ a ∈ Finset.range (Q.matchOrder + 1),
        if a = 0 then 0 else (coeff a j : ℂ) * iteratedDeriv k (basisC c c₀ a) (z - D.anchor)) +
      (ev j : ℂ) * iteratedDeriv k (basisC c c₀ (interpolationEven Q.lowerOrder)) (z - D.anchor) +
      (od j : ℂ) * iteratedDeriv k (basisC c c₀ (interpolationOdd Q.lowerOrder)) (z - D.anchor) := by
  have hb := bumpC_analyticOnNhd hc₀
  have hB := fun a => basisC_analyticOnNhd hc₀ hc a
  have hzb : z ∈ poleFree c₀ := poleFree_anti hc₀ hc hz
  set T2 : ℂ → ℂ := fun z => bumpC c₀ (z - D.anchor) * ((D.jet 0 j - b j : ℝ) : ℂ)
  set T3 : ℂ → ℂ := fun z => ∑ a ∈ Finset.range (Q.matchOrder + 1),
    if a = 0 then 0 else (coeff a j : ℂ) * basisC c c₀ a (z - D.anchor)
  set T4 : ℂ → ℂ := fun z => (ev j : ℂ) * basisC c c₀ (interpolationEven Q.lowerOrder) (z - D.anchor)
  set T5 : ℂ → ℂ := fun z => (od j : ℂ) * basisC c c₀ (interpolationOdd Q.lowerOrder) (z - D.anchor)
  have hT3 : ∀ a, AnalyticAt ℂ (fun z => if a = 0 then (0 : ℂ) else
      (coeff a j : ℂ) * basisC c c₀ a (z - D.anchor)) z := by
    intro a
    by_cases ha : a = 0
    · simp only [ha, if_true]; exact analyticAt_const
    · simp only [ha, if_false]; exact analyticAt_translate (hB a) D.anchor _ hz
  have a2 : AnalyticAt ℂ T2 z := analyticAt_translate' hb D.anchor _ hzb
  have a3 : AnalyticAt ℂ T3 z := Finset.analyticAt_fun_sum _ fun a _ => hT3 a
  have a4 : AnalyticAt ℂ T4 z := analyticAt_translate (hB _) D.anchor _ hz
  have a5 : AnalyticAt ℂ T5 z := analyticAt_translate (hB _) D.anchor _ hz
  have hfun : (fun z => iFun D c c₀ coeff ev od z j) =
      fun z => (b j : ℂ) + (((T2 z + T3 z) + T4 z) + T5 z) := by
    funext z; simp only [iFun, interpolationInitial, interpolationBump_eq, interpolationBasis_eq,
      T2, T3, T4, T5]; ring
  rw [hfun, iteratedDeriv_const_add (Nat.pos_of_ne_zero hk)]
  have e1 : (fun z => ((T2 z + T3 z) + T4 z) + T5 z) = ((T2 + T3) + T4) + T5 := rfl
  rw [e1, iteratedDeriv_add ((a2.add a3).add a4).contDiffAt a5.contDiffAt,
    iteratedDeriv_add (a2.add a3).contDiffAt a4.contDiffAt,
    iteratedDeriv_add a2.contDiffAt a3.contDiffAt]
  have d2 : iteratedDeriv k T2 z = iteratedDeriv k (bumpC c₀) (z - D.anchor) *
      ((D.jet 0 j - b j : ℝ) : ℂ) := iteratedDeriv_translate' _ _ _ _ _
  have d3 : iteratedDeriv k T3 z = ∑ a ∈ Finset.range (Q.matchOrder + 1),
      if a = 0 then 0 else (coeff a j : ℂ) * iteratedDeriv k (basisC c c₀ a) (z - D.anchor) := by
    simp only [T3]
    rw [iteratedDeriv_fun_sum (fun a _ => (hT3 a).contDiffAt)]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a = 0
    · simp only [ha, if_true, iteratedDeriv_const]; simp
    · simp only [ha, if_false]; exact iteratedDeriv_translate _ _ _ _ _
  rw [d2, d3, iteratedDeriv_translate, iteratedDeriv_translate]

end Analytic

theorem norm_iteratedDeriv_bumpC_le' {c₀ W : ℝ} (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (hcW : c₀ * W ≤ π / 8) {k : ℕ} (hk : k ≠ 0) {w : ℂ} (hw : |w.im| < W) :
    ‖iteratedDeriv k (bumpC c₀) w‖ ≤ bumpConst k * c₀ := by
  refine (norm_iteratedDeriv_bumpC_le hc₀ hcW k hw).trans ?_
  unfold bumpConst
  rw [show 8 * c₀ / π = (8 / π) * c₀ by ring, mul_pow, ← mul_assoc]
  gcongr
  exact pow_le_of_le_one hc₀.le hc₀1 hk

theorem abs_sub_le_norm_offset (D : OrdinaryInterpolationDatum Q) (j : Fin n) :
    |D.jet 0 j - b j| ≤ ‖D.jet 0 - b‖ := by
  have := norm_le_pi_norm (D.jet 0 - b) j
  simpa [Real.norm_eq_abs] using this

theorem abs_apply_le_norm (v : Space n) (j : Fin n) : |v j| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm v j

section Bounds

variable (D : OrdinaryInterpolationDatum Q) {c c₀ W : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c)
  (hc1 : c ≤ 1) (hW : 0 < W) (hcW : c * W ≤ π / 8) (coeff : ℕ → Space n) (ev od : Space n)
include hc₀ hc hc1 hW hcW

/-- Positive derivatives of the interpolant on the strip `|Im| < W`. -/
theorem norm_iteratedDeriv_iFun_le (j : Fin n) {k : ℕ} (hk : k ≠ 0) {z : ℂ} (hz : |z.im| < W) :
    ‖iteratedDeriv k (fun z => iFun D c c₀ coeff ev od z j) z‖ ≤
      bumpConst k * c₀ * ‖D.jet 0 - b‖ + basisConst W k * iSize Q coeff ev od := by
  have hc0 : 0 ≤ c := hc₀.le.trans hc
  have hzp : z ∈ poleFree c := by
    show c * |z.im| < π / 2
    nlinarith [mul_le_mul_of_nonneg_left hz.le hc0, Real.pi_pos]
  have hzw : |(z - (D.anchor : ℂ)).im| < W := by simpa using hz
  have hc₀W : c₀ * W ≤ π / 8 := le_trans (mul_le_mul_of_nonneg_right hc hW.le) hcW
  rw [iteratedDeriv_iFun D hc₀.le hc coeff ev od j hk hzp]
  have hB : ∀ a, ‖iteratedDeriv k (basisC c c₀ a) (z - D.anchor)‖ ≤ basisConst W k :=
    fun a => norm_iteratedDeriv_basisC_le hc₀.le hc hW hcW a k hzw
  have hb : ‖iteratedDeriv k (bumpC c₀) (z - D.anchor)‖ ≤ bumpConst k * c₀ :=
    norm_iteratedDeriv_bumpC_le' hc₀ (hc.trans hc1) hc₀W hk hzw
  have hK := basisConst_nonneg hW k
  have h1 : ‖iteratedDeriv k (bumpC c₀) (z - D.anchor) * ((D.jet 0 j - b j : ℝ) : ℂ)‖ ≤
      bumpConst k * c₀ * ‖D.jet 0 - b‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hb (abs_sub_le_norm_offset D j) (abs_nonneg _)
      (mul_nonneg (bumpConst_nonneg k) hc₀.le)
  have h2 : ‖∑ a ∈ Finset.range (Q.matchOrder + 1),
      (if a = 0 then 0 else (coeff a j : ℂ) * iteratedDeriv k (basisC c c₀ a) (z - D.anchor))‖ ≤
      ∑ a ∈ Finset.range (Q.matchOrder + 1), basisConst W k * ‖coeff a‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    split_ifs
    · rw [norm_zero]; positivity
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (hB a) (abs_apply_le_norm _ j) (abs_nonneg _) hK
  have h3 : ∀ (v : Space n) (a : ℕ),
      ‖(v j : ℂ) * iteratedDeriv k (basisC c c₀ a) (z - D.anchor)‖ ≤ basisConst W k * ‖v‖ := by
    intro v a
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul (hB a) (abs_apply_le_norm _ j) (abs_nonneg _) hK
  calc _ ≤ ‖iteratedDeriv k (bumpC c₀) (z - D.anchor) * ((D.jet 0 j - b j : ℝ) : ℂ)‖ +
        ‖∑ a ∈ Finset.range (Q.matchOrder + 1),
          (if a = 0 then 0 else (coeff a j : ℂ) * iteratedDeriv k (basisC c c₀ a) (z - D.anchor))‖ +
        ‖(ev j : ℂ) * iteratedDeriv k (basisC c c₀ (interpolationEven Q.lowerOrder)) (z - D.anchor)‖ +
        ‖(od j : ℂ) * iteratedDeriv k (basisC c c₀ (interpolationOdd Q.lowerOrder)) (z - D.anchor)‖ :=
        norm_add₄_le
    _ ≤ bumpConst k * c₀ * ‖D.jet 0 - b‖ +
        (∑ a ∈ Finset.range (Q.matchOrder + 1), basisConst W k * ‖coeff a‖) +
        basisConst W k * ‖ev‖ + basisConst W k * ‖od‖ := by
        exact add_le_add (add_le_add (add_le_add h1 h2) (h3 ev _)) (h3 od _)
    _ = _ := by rw [← Finset.mul_sum]; unfold iSize; ring

end Bounds

theorem norm_tanh_mul_le {c : ℝ} (hc : 0 ≤ c) {w : ℂ} (hw : c * |w.im| ≤ π / 4) :
    ‖tanh ((c : ℂ) * w)‖ ≤ 1 := by
  apply norm_tanh_le_one
  rw [im_mul_ofReal, abs_mul, abs_of_nonneg hc]; exact hw

/-- Deviation from the value bump term on the strip, and from the germ. -/
theorem norm_iFun_sub_le (D : OrdinaryInterpolationDatum Q) {c c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc : c₀ ≤ c) (coeff : ℕ → Space n) (ev od : Space n) (j : Fin n) {z : ℂ}
    (hz : c * |z.im| ≤ π / 4) :
    ‖iFun D c c₀ coeff ev od z j -
        ((b j : ℂ) + bumpC c₀ (z - D.anchor) * ((D.jet 0 j - b j : ℝ) : ℂ))‖ ≤
      ‖bumpC c₀ (z - D.anchor)‖ * iSize Q coeff ev od := by
  have hzw : c * |(z - (D.anchor : ℂ)).im| ≤ π / 4 := by simpa using hz
  have hT : ∀ a, ‖basisC c c₀ a (z - D.anchor)‖ ≤ ‖bumpC c₀ (z - D.anchor)‖ := by
    intro a
    rw [basisC, norm_mul, norm_pow]
    calc ‖bumpC c₀ (z - D.anchor)‖ * ‖tanh ((c : ℂ) * (z - D.anchor))‖ ^ a
        ≤ ‖bumpC c₀ (z - D.anchor)‖ * 1 ^ a := by
          gcongr; exact norm_tanh_mul_le (hc₀.trans hc) hzw
      _ = _ := by simp
  have hrw : iFun D c c₀ coeff ev od z j -
      ((b j : ℂ) + bumpC c₀ (z - D.anchor) * ((D.jet 0 j - b j : ℝ) : ℂ)) =
      (∑ a ∈ Finset.range (Q.matchOrder + 1),
        if a = 0 then 0 else (coeff a j : ℂ) * basisC c c₀ a (z - D.anchor)) +
      (ev j : ℂ) * basisC c c₀ (interpolationEven Q.lowerOrder) (z - D.anchor) +
      (od j : ℂ) * basisC c c₀ (interpolationOdd Q.lowerOrder) (z - D.anchor) := by
    simp only [iFun, interpolationInitial, interpolationBump_eq, interpolationBasis_eq]; ring
  rw [hrw]
  set β := ‖bumpC c₀ (z - D.anchor)‖
  have hβ : 0 ≤ β := norm_nonneg _
  have h2 : ‖∑ a ∈ Finset.range (Q.matchOrder + 1),
      (if a = 0 then 0 else (coeff a j : ℂ) * basisC c c₀ a (z - D.anchor))‖ ≤
      ∑ a ∈ Finset.range (Q.matchOrder + 1), β * ‖coeff a‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    split_ifs
    · rw [norm_zero]; positivity
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (hT a) (abs_apply_le_norm _ j) (abs_nonneg _) hβ
  have h3 : ∀ (v : Space n) (a : ℕ), ‖(v j : ℂ) * basisC c c₀ a (z - D.anchor)‖ ≤ β * ‖v‖ := by
    intro v a
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul (hT a) (abs_apply_le_norm _ j) (abs_nonneg _) hβ
  calc _ ≤ ‖∑ a ∈ Finset.range (Q.matchOrder + 1),
          (if a = 0 then 0 else (coeff a j : ℂ) * basisC c c₀ a (z - D.anchor))‖ +
        ‖(ev j : ℂ) * basisC c c₀ (interpolationEven Q.lowerOrder) (z - D.anchor)‖ +
        ‖(od j : ℂ) * basisC c c₀ (interpolationOdd Q.lowerOrder) (z - D.anchor)‖ :=
        norm_add₃_le
    _ ≤ (∑ a ∈ Finset.range (Q.matchOrder + 1), β * ‖coeff a‖) + β * ‖ev‖ + β * ‖od‖ := by
        exact add_le_add (add_le_add h2 (h3 ev _)) (h3 od _)
    _ = _ := by rw [← Finset.mul_sum]; unfold iSize; ring

theorem norm_iFun_sub_germ_le (D : OrdinaryInterpolationDatum Q) {c c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc : c₀ ≤ c) (coeff : ℕ → Space n) (ev od : Space n) (j : Fin n) {z : ℂ}
    (hz : c * |z.im| ≤ π / 4) :
    ‖iFun D c c₀ coeff ev od z j - (b j : ℂ)‖ ≤
      ‖bumpC c₀ (z - D.anchor)‖ * (‖D.jet 0 - b‖ + iSize Q coeff ev od) := by
  have h := norm_iFun_sub_le D hc₀ hc coeff ev od j hz
  have h2 : ‖bumpC c₀ (z - D.anchor) * ((D.jet 0 j - b j : ℝ) : ℂ)‖ ≤
      ‖bumpC c₀ (z - D.anchor)‖ * ‖D.jet 0 - b‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_norm_offset D j) (norm_nonneg _)
  calc ‖iFun D c c₀ coeff ev od z j - (b j : ℂ)‖
      = ‖(iFun D c c₀ coeff ev od z j -
          ((b j : ℂ) + bumpC c₀ (z - D.anchor) * ((D.jet 0 j - b j : ℝ) : ℂ))) +
        bumpC c₀ (z - D.anchor) * ((D.jet 0 j - b j : ℝ) : ℂ)‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

end Hilbert16.ImplicitRoots
