import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Add
import Hilbert16.ScalarSubdivision.FarNumerator
/-! # Exact leading-term normalization and logarithmic derivative bounds -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open scoped BigOperators

variable {N : ℕ}

def numeratorRatio (c : Fin (N + 1) → ℝ) (r l : Fin (N + 1)) (u : ℝ) : ℝ :=
  (c l / c r) * u ^ ((l.val : ℤ) - r.val)

theorem numeratorRatio_eq_div (c : Fin (N + 1) → ℝ) (r l : Fin (N + 1))
    {u : ℝ} (hu : u ≠ 0) :
    numeratorRatio c r l u = (c l * u ^ l.val) / (c r * u ^ r.val) := by
  rw [numeratorRatio, zpow_sub₀ hu, zpow_natCast, zpow_natCast]
  ring

theorem abs_numeratorRatio (c : Fin (N + 1) → ℝ) (r l : Fin (N + 1))
    {u : ℝ} (hu : 0 < u) :
    |numeratorRatio c r l u| = numeratorTerm c u l / numeratorTerm c u r := by
  rw [numeratorRatio_eq_div c r l (ne_of_gt hu), abs_div, abs_mul, abs_mul,
    abs_pow, abs_pow, abs_of_pos hu]
  rfl

theorem hasDerivAt_numeratorRatio (c : Fin (N + 1) → ℝ) (r l : Fin (N + 1))
    {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (numeratorRatio c r l)
      (((l.val : ℝ) - r.val) * numeratorRatio c r l u / u) u := by
  change HasDerivAt (fun v : ℝ => (c l / c r) * v ^ ((l.val : ℤ) - r.val)) _ u
  apply ((hasDerivAt_zpow ((l.val : ℤ) - r.val) u (Or.inl hu)).const_mul (c l / c r)).congr_deriv
  simp only [numeratorRatio, zpow_sub₀ hu, zpow_one, Int.cast_sub, Int.cast_natCast]
  ring

def numeratorCorrection (c : Fin (N + 1) → ℝ) (r : Fin (N + 1)) (u : ℝ) : ℝ :=
  ∑ l ∈ Finset.univ.erase r, numeratorRatio c r l u

def numeratorLogCorrection (c : Fin (N + 1) → ℝ) (r : Fin (N + 1)) (u : ℝ) : ℝ :=
  ∑ l ∈ Finset.univ.erase r, ((l.val : ℝ) - r.val) * numeratorRatio c r l u

theorem hasDerivAt_numeratorCorrection (c : Fin (N + 1) → ℝ) (r : Fin (N + 1))
    {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (numeratorCorrection c r) (numeratorLogCorrection c r u / u) u := by
  unfold numeratorCorrection
  rw [numeratorLogCorrection, Finset.sum_div]
  exact HasDerivAt.fun_sum (fun l _ => hasDerivAt_numeratorRatio c r l hu)

theorem numeratorCorrection_log_deriv (c : Fin (N + 1) → ℝ) (r : Fin (N + 1))
    {u : ℝ} (hu : u ≠ 0) :
    u * deriv (numeratorCorrection c r) u = numeratorLogCorrection c r u := by
  rw [(hasDerivAt_numeratorCorrection c r hu).deriv]
  field_simp

/-- The leading monomial is factored exactly, including every zero
coefficient and constant numerator. Source: 09-subdivision.tex:213–242. -/
theorem numerator_leading_factorization (c : Fin (N + 1) → ℝ) (r : Fin (N + 1))
    {u : ℝ} (hu : u ≠ 0) (hr : c r ≠ 0) :
    (∑ l, c l * u ^ l.val) = c r * u ^ r.val * (1 + numeratorCorrection c r u) := by
  have hne : c r * u ^ r.val ≠ 0 := mul_ne_zero hr (pow_ne_zero _ hu)
  have heq : c r * u ^ r.val * numeratorCorrection c r u =
      ∑ l ∈ Finset.univ.erase r, c l * u ^ l.val := by
    unfold numeratorCorrection
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [numeratorRatio_eq_div c r l hu]
    field_simp
  rw [mul_add, mul_one, heq]
  exact (Finset.add_sum_erase Finset.univ (fun l : Fin (N + 1) => c l * u ^ l.val)
    (Finset.mem_univ r)).symm

theorem numerator_degree_difference_le (r l : Fin (N + 1)) :
    |(l.val : ℝ) - r.val| ≤ N := by
  have hl : (l.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ l.isLt
  have hr : (r.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ r.isLt
  have hl0 : (0 : ℝ) ≤ l.val := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r.val := Nat.cast_nonneg _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem numeratorCorrection_bounds (c : Fin (N + 1) → ℝ) (r : Fin (N + 1))
    {u δ : ℝ} (hu : 0 < u)
    (hdom : ∀ l, l ≠ r → numeratorTerm c u l / numeratorTerm c u r < δ) :
    |numeratorCorrection c r u| ≤ (N : ℝ) * δ ∧
      |numeratorLogCorrection c r u| ≤ (N : ℝ) ^ 2 * δ := by
  have hcard : (Finset.univ.erase r : Finset (Fin (N + 1))).card = N := by simp
  have hratio (l : Fin (N + 1)) (hl : l ∈ Finset.univ.erase r) :
      |numeratorRatio c r l u| ≤ δ := by
    rw [abs_numeratorRatio c r l hu]
    exact (hdom l (Finset.mem_erase.mp hl).1).le
  constructor
  · calc
      |numeratorCorrection c r u| ≤ ∑ l ∈ Finset.univ.erase r, |numeratorRatio c r l u| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ Finset.univ.erase r, δ := Finset.sum_le_sum hratio
      _ = (N : ℝ) * δ := by simp [hcard]
  · calc
      |numeratorLogCorrection c r u| ≤
          ∑ l ∈ Finset.univ.erase r, |((l.val : ℝ) - r.val) * numeratorRatio c r l u| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ Finset.univ.erase r, (N : ℝ) * δ := by
        apply Finset.sum_le_sum
        intro l hl
        rw [abs_mul]
        exact mul_le_mul (numerator_degree_difference_le r l) (hratio l hl)
          (abs_nonneg _) (Nat.cast_nonneg _)
      _ = (N : ℝ) ^ 2 * δ := by simp [hcard]; ring

/-- Both the correction and its logarithmic state derivative become
uniformly small with the far ratio. Source: 09-subdivision.tex:243–254. -/
theorem numeratorCorrection_small (c : Fin (N + 1) → ℝ) (r : Fin (N + 1))
    {u δ ε : ℝ} (hu : 0 < u)
    (hdom : ∀ l, l ≠ r → numeratorTerm c u l / numeratorTerm c u r < δ)
    (hsmall : (N : ℝ) * (N + 1) * δ < ε) :
    |numeratorCorrection c r u| + |u * deriv (numeratorCorrection c r) u| < ε := by
  rw [numeratorCorrection_log_deriv c r (ne_of_gt hu)]
  obtain ⟨h0, h1⟩ := numeratorCorrection_bounds c r hu hdom
  nlinarith

#print axioms numerator_leading_factorization
#print axioms numeratorCorrection_log_deriv
#print axioms numeratorCorrection_small

end Hilbert16.ScalarSubdivision
