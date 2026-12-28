import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.BigOperators.Fin
/-!
# Root multiplicities of a monic polynomial without subleading term
-/

namespace Hilbert16.SetCells.Reduced

/-- A monic polynomial `w ^ (d + 1) + ∑_{j < d} c_j w ^ j` (no `w ^ d` term) with some
nonzero lower coefficient has every root of multiplicity at most `d`.
Source: refs/lion-rolin-1997-aif-1583.txt:694–700 (`Q` est `w`-général d'ordre au plus
`d − 1` puisque `|c_{k,k}| = 1`).

Sketch. If the order at `w₀` were at least `d + 1`, the polynomial would be divisible by
`(w − w₀) ^ (d + 1)` (e.g. via `Polynomial.rootMultiplicity` and
`analyticOrderAt` of polynomial functions, or the vanishing of the derivatives of order
`≤ d` at `w₀`); being monic of degree `d + 1` it equals `(w − w₀) ^ (d + 1)`. Its
`w ^ d` coefficient `−(d + 1) w₀` must be `0`, so `w₀ = 0` and the polynomial is
`w ^ (d + 1)`, i.e. all `c_j = 0`, a contradiction. -/
private lemma iteratedDeriv_shifted_pow (m k : ℕ) (w₀ : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (w₀ + t) ^ m) 0 = m.descFactorial k * w₀ ^ (m - k) := by
  have h := congr_fun (iteratedDeriv_comp_const_add k (· ^ m) w₀) 0
  simp only [add_zero] at h
  rw [h, iteratedDeriv_pow]

private lemma iteratedDeriv_sum_shifted {d : ℕ} (c : Fin d → ℝ) (k : ℕ) (w₀ : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ ∑ j : Fin d, c j * (w₀ + t) ^ (j : ℕ)) 0 =
      ∑ j : Fin d, c j * iteratedDeriv k (fun t : ℝ ↦ (w₀ + t) ^ (j : ℕ)) 0 := by
  have h_sum := iteratedDeriv_fun_sum (x := (0 : ℝ)) (n := k) (I := Finset.univ)
    (f := fun (j : Fin d) (t : ℝ) ↦ c j * (w₀ + t) ^ (j : ℕ))
    (fun j _ ↦ ContDiffAt.of_le (by fun_prop) le_top)
  rw [h_sum]
  congr 1 with j
  exact iteratedDeriv_const_mul (c j) (ContDiffAt.of_le (by fun_prop) le_top)

private lemma iteratedDeriv_sum_at_d {d : ℕ} (c : Fin d → ℝ) (w₀ : ℝ) :
    iteratedDeriv d (fun t : ℝ ↦ ∑ j : Fin d, c j * (w₀ + t) ^ (j : ℕ)) 0 = 0 := by
  rw [iteratedDeriv_sum_shifted]
  simp only [iteratedDeriv_shifted_pow]
  have h (j : Fin d) : ((j : ℕ).descFactorial d : ℝ) = 0 := by
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Fin.isLt j)]
    push_cast
    rfl
  simp [h]

private lemma w₀_eq_zero_of_iteratedDeriv_d {d : ℕ} (c : Fin d → ℝ) (w₀ : ℝ)
    (hder : iteratedDeriv d (fun t : ℝ ↦ (w₀ + t) ^ (d + 1) + ∑ j : Fin d, c j * (w₀ + t) ^ (j : ℕ)) 0 = 0) :
    w₀ = 0 := by
  have h_add : iteratedDeriv d (fun t : ℝ ↦ (w₀ + t) ^ (d + 1) + ∑ j : Fin d, c j * (w₀ + t) ^ (j : ℕ)) 0 =
      iteratedDeriv d (fun t : ℝ ↦ (w₀ + t) ^ (d + 1)) 0 +
      iteratedDeriv d (fun t : ℝ ↦ ∑ j : Fin d, c j * (w₀ + t) ^ (j : ℕ)) 0 := by
    apply iteratedDeriv_add
    · exact ContDiffAt.of_le (by fun_prop) le_top
    · exact ContDiffAt.of_le (by fun_prop) le_top
  rw [h_add, iteratedDeriv_sum_at_d, add_zero, iteratedDeriv_shifted_pow] at hder
  have hpow : d + 1 - d = 1 := by lia
  rw [hpow, pow_one] at hder
  have hpos : ((d + 1).descFactorial d : ℝ) ≠ 0 := by
    have : 0 < (d + 1).descFactorial d := Nat.descFactorial_pos.mpr (by lia)
    exact Nat.cast_ne_zero.mpr (by lia)
  exact (mul_eq_zero.mp hder).resolve_left hpos

private lemma c_eq_zero_of_iteratedDeriv_zero {d : ℕ} (c : Fin d → ℝ)
    (hder : ∀ i < d + 1, iteratedDeriv i (fun t : ℝ ↦ (0 + t) ^ (d + 1) + ∑ j : Fin d, c j * (0 + t) ^ (j : ℕ)) 0 = 0) :
    c = 0 := by
  have hder' : ∀ i < d + 1, iteratedDeriv i (fun t : ℝ ↦ t ^ (d + 1) + ∑ j : Fin d, c j * t ^ (j : ℕ)) 0 = 0 := by
    intro i hi
    have h_eq : (fun t : ℝ ↦ (0 + t) ^ (d + 1) + ∑ j : Fin d, c j * (0 + t) ^ (j : ℕ)) =
        (fun t : ℝ ↦ t ^ (d + 1) + ∑ j : Fin d, c j * t ^ (j : ℕ)) := by
      funext t
      simp only [zero_add]
    rw [← h_eq]
    exact hder i hi
  ext ⟨i, hi⟩
  have hi_lt : i < d + 1 := by lia
  have h_i := hder' i hi_lt
  have h_add : iteratedDeriv i (fun t : ℝ ↦ t ^ (d + 1) + ∑ j : Fin d, c j * t ^ (j : ℕ)) 0 =
      iteratedDeriv i (· ^ (d + 1)) 0 +
      iteratedDeriv i (fun t : ℝ ↦ ∑ j : Fin d, c j * t ^ (j : ℕ)) 0 := by
    apply iteratedDeriv_add
    · exact ContDiffAt.of_le (by fun_prop) le_top
    · exact ContDiffAt.of_le (by fun_prop) le_top
  rw [h_add] at h_i
  have h_pow1 : iteratedDeriv i (· ^ (d + 1)) (0 : ℝ) = 0 := by
    rw [iteratedDeriv_fun_pow_zero]
    split_ifs with h_eq
    · lia
    · push_cast; rfl
  have h_sum : iteratedDeriv i (fun t : ℝ ↦ ∑ j : Fin d, c j * t ^ (j : ℕ)) 0 =
      ∑ j : Fin d, c j * iteratedDeriv i (· ^ (j : ℕ)) 0 := by
    have h_s := iteratedDeriv_fun_sum (x := (0 : ℝ)) (n := i) (I := Finset.univ)
      (f := fun (j : Fin d) (t : ℝ) ↦ c j * t ^ (j : ℕ))
      (fun j _ ↦ ContDiffAt.of_le (by fun_prop) le_top)
    rw [h_s]
    congr 1 with j
    exact iteratedDeriv_const_mul (c j) (ContDiffAt.of_le (by fun_prop) le_top)
  rw [h_pow1, zero_add, h_sum] at h_i
  have h_term (j : Fin d) : iteratedDeriv i (· ^ (j : ℕ)) (0 : ℝ) = if (j : ℕ) = i then (i.factorial : ℝ) else 0 := by
    rw [iteratedDeriv_fun_pow_zero]
    split_ifs with h1 h2
    · subst h1; rfl
    · lia
    · lia
    · push_cast; rfl
  simp_rw [h_term] at h_i
  have h_eval : (∑ j : Fin d, c j * if (j : ℕ) = i then (i.factorial : ℝ) else 0) =
      c ⟨i, hi⟩ * i.factorial := by
    rw [Finset.sum_eq_single (a := ⟨i, hi⟩)]
    · simp
    · intro j _ hj
      have : (j : ℕ) ≠ i := by
        intro heq
        apply hj
        ext
        exact heq
      simp [this]
    · intro hj
      exact (hj (Finset.mem_univ _)).elim
  rw [h_eval] at h_i
  have h_fac : (i.factorial : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have : c ⟨i, hi⟩ = 0 := (mul_eq_zero.mp h_i).resolve_right h_fac
  simpa using this

theorem tschirnhaus_order_le {d : ℕ} (c : Fin d → ℝ) (hc : c ≠ 0) (w₀ : ℝ) :
    analyticOrderAt (fun t : ℝ => (w₀ + t) ^ (d + 1) +
      ∑ j : Fin d, c j * (w₀ + t) ^ (j : ℕ)) 0 ≤ (d : ℕ∞) := by
  by_contra h
  have h_order : (↑(d + 1) : ℕ∞) ≤ analyticOrderAt (fun t : ℝ => (w₀ + t) ^ (d + 1) +
      ∑ j : Fin d, c j * (w₀ + t) ^ (j : ℕ)) 0 := by
    have : (d : ℕ∞) < analyticOrderAt (fun t : ℝ => (w₀ + t) ^ (d + 1) +
        ∑ j : Fin d, c j * (w₀ + t) ^ (j : ℕ)) 0 := not_le.mp h
    have h2 : (d : ℕ∞) + 1 ≤ _ := (ENat.add_one_le_iff (ENat.natCast_ne_top d)).mpr this
    rwa [← Nat.cast_add_one] at h2
  have h_all : ∀ i < d + 1, iteratedDeriv i (fun t : ℝ => (w₀ + t) ^ (d + 1) +
      ∑ j : Fin d, c j * (w₀ + t) ^ (j : ℕ)) 0 = 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (by fun_prop)).mp h_order
  have h_d := h_all d (by lia)
  have hw₀ : w₀ = 0 := w₀_eq_zero_of_iteratedDeriv_d c w₀ h_d
  subst hw₀
  have hc_zero : c = 0 := c_eq_zero_of_iteratedDeriv_zero c h_all
  exact hc hc_zero

end Hilbert16.SetCells.Reduced
