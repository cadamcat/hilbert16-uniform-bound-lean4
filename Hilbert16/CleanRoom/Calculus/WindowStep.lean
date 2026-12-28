import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
/-! # Smooth windows on the line

A smooth window is one on an interval and vanishes outside a larger one. Its first two derivatives are bounded by the
powers of the width of the margin at which they are taken, with a constant independent of the window.
Source: `02-flags.tex:581–634`; `03-separation.tex:278–290`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology ContDiff

/-- The first derivatives of the smooth step are bounded. -/
theorem smoothTransition_jets (N : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ r ≤ N, ∀ x : ℝ, |iteratedDeriv r Real.smoothTransition x| ≤ c := by
  have single (r : ℕ) : ∃ c : ℝ, ∀ x : ℝ, |iteratedDeriv r Real.smoothTransition x| ≤ c := by
    have smooth : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have continuous : Continuous (iteratedDeriv r Real.smoothTransition) :=
      smooth.continuous_iteratedDeriv r (by exact_mod_cast le_top)
    obtain ⟨c, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) continuous.continuousOn
    refine ⟨max c 1, fun x => ?_⟩
    by_cases inside : x ∈ Icc (0 : ℝ) 1
    · exact (bound x inside).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right c 1)
      have constant (a : ℝ) (ha : |a| ≤ 1) (germ : Real.smoothTransition =ᶠ[𝓝 x] fun _ => a) :
          |iteratedDeriv r Real.smoothTransition x| ≤ 1 := by
        rw [germ.iteratedDeriv_eq r, iteratedDeriv_const]
        split_ifs
        · exact ha
        · simp
      rcases lt_or_ge x 0 with left | right
      · exact constant 0 (by simp) ((eventually_lt_nhds left).mono fun y hy =>
          Real.smoothTransition.zero_of_nonpos hy.le)
      · have large : 1 < x := by
          by_contra! h
          exact inside ⟨right, h⟩
        exact constant 1 (by simp) ((eventually_gt_nhds large).mono fun y hy =>
          Real.smoothTransition.one_of_one_le hy.le)
  choose c bound using single
  refine ⟨1 + ∑ r ∈ Finset.range (N + 1), |c r|, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    fun r hr x => (bound r x).trans ((le_abs_self _).trans ?_)⟩
  have h := Finset.single_le_sum (f := fun r => |c r|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  linarith

/-- The window which is one on `[p₂, q₂]` and vanishes outside `[p, q]`. -/
def windowStep (p p₂ q₂ q t : ℝ) : ℝ :=
  Real.smoothTransition ((p₂ - p)⁻¹ * (t - p)) * Real.smoothTransition ((q - q₂)⁻¹ * (q - t))

section Window

variable {p p₂ q₂ q : ℝ}

theorem windowStep_contDiff : ContDiff ℝ ∞ (windowStep p p₂ q₂ q) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem windowStep_mem (t : ℝ) : 0 ≤ windowStep p p₂ q₂ q t ∧ windowStep p p₂ q₂ q t ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

theorem windowStep_left (low : p < p₂) {t : ℝ} (past : p₂ ≤ t) :
    Real.smoothTransition ((p₂ - p)⁻¹ * (t - p)) = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr low)]
  linarith

theorem windowStep_right (high : q₂ < q) {t : ℝ} (before : t ≤ q₂) :
    Real.smoothTransition ((q - q₂)⁻¹ * (q - t)) = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr high)]
  linarith

theorem windowStep_one (low : p < p₂) (high : q₂ < q) {t : ℝ} (h₁ : p₂ ≤ t) (h₂ : t ≤ q₂) :
    windowStep p p₂ q₂ q t = 1 := by
  rw [windowStep, windowStep_left low h₁, windowStep_right high h₂, one_mul]

theorem windowStep_zero (low : p < p₂) (high : q₂ < q) {t : ℝ} (outside : t ∉ Ioo p q) : windowStep p p₂ q₂ q t = 0 := by
  rcases le_or_gt t p with h | h
  · rw [windowStep, Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sub_pos.mpr low).le) (by linarith)
  · have : q ≤ t := not_lt.mp fun h' => outside ⟨h, h'⟩
    rw [windowStep, Real.smoothTransition.zero_of_nonpos (x := (q - q₂)⁻¹ * (q - t)), mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sub_pos.mpr high).le) (by linarith)

private theorem affine_jet {c : ℝ} {N : ℕ} (bound : ∀ r ≤ N, ∀ x : ℝ, |iteratedDeriv r Real.smoothTransition x| ≤ c)
    (a d : ℝ) {r : ℕ} (hr : r ≤ N) (t : ℝ) :
    |iteratedDeriv r (fun x => Real.smoothTransition (a * x + d)) t| ≤ |a| ^ r * c := by
  have shift : ContDiff ℝ r (fun x => Real.smoothTransition (x + d)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have eq : iteratedDeriv r (fun x => Real.smoothTransition (a * x + d)) t =
      a ^ r * iteratedDeriv r Real.smoothTransition (a * t + d) := by
    have h := congrFun (iteratedDeriv_comp_const_mul shift a) t
    rw [h]
    congr 1
    exact congrFun (iteratedDeriv_comp_add_const r Real.smoothTransition d) (a * t)
  rw [eq, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (bound r hr _) (by positivity)

/-- The jets of a window at a point are bounded by the powers of the inverse width of the margin of this point. -/
theorem windowStep_jets (N : ℕ) : ∃ c : ℝ, 1 ≤ c ∧ ∀ {p p₂ q₂ q : ℝ}, p < p₂ → p₂ < q₂ → q₂ < q →
    ∀ (t A : ℝ), 1 ≤ A → (t ≤ p₂ → (p₂ - p)⁻¹ ≤ A) → (q₂ ≤ t → (q - q₂)⁻¹ ≤ A) →
      ∀ r ≤ N, |iteratedDeriv r (windowStep p p₂ q₂ q) t| ≤ c * A ^ r := by
  obtain ⟨c, c1, bound⟩ := smoothTransition_jets N
  refine ⟨c, c1, fun {p p₂ q₂ q} low middle high t A A1 left right r hr => ?_⟩
  have c0 : 0 ≤ c := zero_le_one.trans c1
  have finish {a : ℝ} (ha : 0 ≤ a) (le : a ≤ A) : a ^ r * c ≤ c * A ^ r := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha le r) c0
  by_cases h₁ : t ≤ p₂
  · have germ : windowStep p p₂ q₂ q =ᶠ[𝓝 t] fun x => Real.smoothTransition ((p₂ - p)⁻¹ * x + -((p₂ - p)⁻¹ * p)) := by
      filter_upwards [eventually_lt_nhds (h₁.trans_lt middle)] with x hx
      rw [windowStep, windowStep_right high hx.le, mul_one]
      congr 1
      ring
    rw [germ.iteratedDeriv_eq r]
    have positive : 0 ≤ (p₂ - p)⁻¹ := inv_nonneg.mpr (sub_pos.mpr low).le
    have h := affine_jet bound (p₂ - p)⁻¹ (-((p₂ - p)⁻¹ * p)) hr t
    rw [abs_of_nonneg positive] at h
    exact h.trans (finish positive (left h₁))
  · by_cases h₂ : q₂ ≤ t
    · have germ : windowStep p p₂ q₂ q =ᶠ[𝓝 t] fun x => Real.smoothTransition (-(q - q₂)⁻¹ * x + (q - q₂)⁻¹ * q) := by
        filter_upwards [eventually_gt_nhds (middle.trans_le h₂)] with x hx
        rw [windowStep, windowStep_left low hx.le, one_mul]
        congr 1
        ring
      rw [germ.iteratedDeriv_eq r]
      have positive : 0 ≤ (q - q₂)⁻¹ := inv_nonneg.mpr (sub_pos.mpr high).le
      have h := affine_jet bound (-(q - q₂)⁻¹) ((q - q₂)⁻¹ * q) hr t
      rw [abs_neg, abs_of_nonneg positive] at h
      exact h.trans (finish positive (right h₂))
    · have germ : windowStep p p₂ q₂ q =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [eventually_gt_nhds (not_le.mp h₁), eventually_lt_nhds (not_le.mp h₂)] with x h h'
        exact windowStep_one low high h.le h'.le
      have one : 1 ≤ c * A ^ r := one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ A1)
      rw [germ.iteratedDeriv_eq r, iteratedDeriv_const]
      split_ifs
      · simpa using one
      · simpa using zero_le_one.trans one

end Window

#print axioms windowStep_jets

end Hilbert16.CleanRoom
