import Mathlib.Data.Nat.Choose.Sum
import Hilbert16.TerminalModels.PolynomialCoordinates
/-! # Exact affine normalization of planar polynomial coefficients -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint

def affinePowerCoefficient (m i : ℕ) (x h : ℝ) : ℝ :=
  (m.choose i : ℝ) * x ^ (m - i) * h ^ i

theorem affine_power_expansion (d m : ℕ) (hm : m ≤ d) (x h t : ℝ) :
    (x + h * t) ^ m = ∑ i : Fin (d + 1), affinePowerCoefficient m i x h * t ^ (i : ℕ) := by
  classical
  have hext : (∑ i ∈ Finset.range (m + 1), affinePowerCoefficient m i x h * t ^ i) =
      ∑ i ∈ Finset.range (d + 1), affinePowerCoefficient m i x h * t ^ i := by
    apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hm 1))
    intro i hi hnot
    have hmi : m < i := by simpa using hnot
    simp [affinePowerCoefficient, Nat.choose_eq_zero_of_lt hmi]
  rw [← Finset.sum_range (fun i : ℕ => affinePowerCoefficient m i x h * t ^ i), ← hext]
  rw [add_comm x (h * t), add_pow]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [affinePowerCoefficient, mul_pow]
  ring

def affineCoefficient (d : ℕ) (c : Fin (d + 1) → Fin (d + 1) → ℝ)
    (x y h k : ℝ) (i j : Fin (d + 1)) : ℝ :=
  ∑ m : Fin (d + 1), ∑ n : Fin (d + 1),
    c m n * affinePowerCoefficient m i x h * affinePowerCoefficient n j y k

/-- Affine rescaling retains an exact finite polynomial identity before any
physical endpoint or solution equation is imposed. -/
theorem affine_polynomial_expansion (d : ℕ)
    (c : Fin (d + 1) → Fin (d + 1) → ℝ) (x y h k s z : ℝ) :
    (∑ m : Fin (d + 1), ∑ n : Fin (d + 1),
      c m n * (x + h * s) ^ (m : ℕ) * (y + k * z) ^ (n : ℕ)) =
    ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      affineCoefficient d c x y h k i j * s ^ (i : ℕ) * z ^ (j : ℕ) := by
  classical
  have hp (m : Fin (d + 1)) : (x + h * s) ^ (m : ℕ) =
      ∑ i : Fin (d + 1), affinePowerCoefficient m i x h * s ^ (i : ℕ) :=
    affine_power_expansion d m (Nat.le_of_lt_succ m.isLt) x h s
  have hq (n : Fin (d + 1)) : (y + k * z) ^ (n : ℕ) =
      ∑ j : Fin (d + 1), affinePowerCoefficient n j y k * z ^ (j : ℕ) :=
    affine_power_expansion d n (Nat.le_of_lt_succ n.isLt) y k z
  simp_rw [hp, Finset.mul_sum, Finset.sum_mul]
  simp_rw [hq, Finset.mul_sum]
  have hswap := Finset.sum_comm (s := (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))))
    (t := (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))))
    (f := fun old new =>
      c old.1 old.2 * (affinePowerCoefficient old.1 new.1 x h * s ^ (new.1 : ℕ)) *
        (affinePowerCoefficient old.2 new.2 y k * z ^ (new.2 : ℕ)))
  simp only [Fintype.sum_prod_type] at hswap
  rw [hswap]
  unfold affineCoefficient
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  ring

theorem eval_affine_polynomial (d : ℕ) (p : MvPolynomial (Fin 2) ℝ)
    (hp : p.totalDegree ≤ d) (x y h k s z : ℝ) :
    MvPolynomial.eval ![x + h * s, y + k * z] p =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        affineCoefficient d (fun m n => p.coeff (bivariateExponent m n))
          x y h k i j * s ^ (i : ℕ) * z ^ (j : ℕ) := by
  rw [eval_rectangular_sum d p hp]
  exact affine_polynomial_expansion d _ x y h k s z

#print axioms affine_polynomial_expansion
#print axioms eval_affine_polynomial

end Hilbert16.TerminalModels
