import Mathlib.Analysis.RCLike.Basic
import Hilbert16.TerminalModels.CoordinateEuler
import Hilbert16.TerminalModels.DiagonalWords
import Hilbert16.TerminalModels.MultilinearCoordinates
import Hilbert16.TerminalModels.SeriesMultipliers
/-! # Analytic rational diagonal primitives and resonant remainders -/

noncomputable section

namespace Hilbert16.TerminalModels

open scoped BigOperators Topology
open Filter

universe u

variable {𝕜 : Type u} [RCLike 𝕜] {n m : ℕ}

def diagonalPrimitiveMultiplier (r : Fin n → ℚ) (lam : ℚ)
    (m : ℕ) (k : Fin m → Fin n) : 𝕜 := (diagonalWordWeight r lam k : 𝕜)⁻¹

def diagonalResonanceMultiplier (r : Fin n → ℚ) (lam : ℚ)
    (m : ℕ) (k : Fin m → Fin n) : 𝕜 :=
  if diagonalWordWeight r lam k = 0 then 1 else 0

theorem diagonalPrimitiveMultiplier_bound (r : Fin n → ℚ) (lam : ℚ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m k, ‖diagonalPrimitiveMultiplier (𝕜 := 𝕜) r lam m k‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := diagonal_word_inverse_bound r lam
  refine ⟨C, hC, ?_⟩
  intro m k
  unfold diagonalPrimitiveMultiplier
  rw [← RCLike.ofReal_ratCast, ← RCLike.ofReal_inv, RCLike.norm_ofReal]
  exact hbound m k

theorem diagonalResonanceMultiplier_bound (r : Fin n → ℚ) (lam : ℚ) (m : ℕ)
    (k : Fin m → Fin n) : ‖diagonalResonanceMultiplier (𝕜 := 𝕜) r lam m k‖ ≤ 1 := by
  classical
  unfold diagonalResonanceMultiplier
  split_ifs <;> simp

theorem diagonal_multiplier_identity (r : Fin n → ℚ) (lam : ℚ) (k : Fin m → Fin n) :
    (1 : 𝕜) = (lam : 𝕜) * diagonalPrimitiveMultiplier r lam m k +
      (∑ i, (r (k i) : 𝕜)) * diagonalPrimitiveMultiplier r lam m k +
      diagonalResonanceMultiplier r lam m k := by
  classical
  have hweight : (diagonalWordWeight r lam k : 𝕜) = (lam : 𝕜) + ∑ i, (r (k i) : 𝕜) := by
    simp [diagonalWordWeight]
  by_cases h : diagonalWordWeight r lam k = 0
  · simp [diagonalPrimitiveMultiplier, diagonalResonanceMultiplier, h]
  · have hcast : (diagonalWordWeight r lam k : 𝕜) ≠ 0 := by exact_mod_cast h
    simp only [diagonalPrimitiveMultiplier, diagonalResonanceMultiplier, if_neg h, add_zero]
    calc
      (1 : 𝕜) = (diagonalWordWeight r lam k : 𝕜) *
          (diagonalWordWeight r lam k : 𝕜)⁻¹ := (mul_inv_cancel₀ hcast).symm
      _ = _ := by rw [hweight]; ring

theorem diagonal_resonance_multiplier_euler (r : Fin n → ℚ) (lam : ℚ)
    (k : Fin m → Fin n) :
    (∑ i, (r (k i) : 𝕜)) * diagonalResonanceMultiplier r lam m k =
      -(lam : 𝕜) * diagonalResonanceMultiplier r lam m k := by
  classical
  by_cases h : diagonalWordWeight r lam k = 0
  · have hweight : (lam : 𝕜) + ∑ i, (r (k i) : 𝕜) = 0 := by
      simpa [diagonalWordWeight] using congrArg (fun q : ℚ => (q : 𝕜)) h
    have heq : (∑ i, (r (k i) : 𝕜)) = -(lam : 𝕜) := by
      apply eq_neg_iff_add_eq_zero.mpr
      simpa only [add_comm] using hweight
    rw [heq]
  · simp [diagonalResonanceMultiplier, h]

def analyticDiagonalPrimitiveSeries (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜)
    (r : Fin n → ℚ) (lam : ℚ) : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜 :=
  coordinateSeries p (diagonalPrimitiveMultiplier r lam)

def analyticDiagonalResonanceSeries (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜)
    (r : Fin n → ℚ) (lam : ℚ) : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜 :=
  coordinateSeries p (diagonalResonanceMultiplier r lam)

theorem analyticDiagonalPrimitiveSeries_radius_pos
    (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜) (hp : 0 < p.radius)
    (r : Fin n → ℚ) (lam : ℚ) : 0 < (analyticDiagonalPrimitiveSeries p r lam).radius := by
  obtain ⟨C, hC, hbound⟩ := diagonalPrimitiveMultiplier_bound (𝕜 := 𝕜) r lam
  exact coordinateSeries_radius_pos p hp _ C hC.le hbound

theorem analyticDiagonalResonanceSeries_radius_pos
    (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜) (hp : 0 < p.radius)
    (r : Fin n → ℚ) (lam : ℚ) : 0 < (analyticDiagonalResonanceSeries p r lam).radius :=
  coordinateSeries_radius_pos p hp _ 1 zero_le_one (diagonalResonanceMultiplier_bound r lam)

/-- The original multilinear coefficients split exactly into the primitive,
its Euler derivative coefficients, and the retained resonance. -/
theorem analytic_diagonal_coefficient_identity
    (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜) (r : Fin n → ℚ) (lam : ℚ)
    (m : ℕ) (x : Fin m → Fin n → 𝕜) :
    p m x = (lam : 𝕜) * analyticDiagonalPrimitiveSeries p r lam m x +
      coordinateEulerSeries p (diagonalPrimitiveMultiplier r lam) (fun j => (r j : 𝕜)) m x +
      analyticDiagonalResonanceSeries p r lam m x := by
  classical
  conv_lhs => rw [← coordinateExpansion_one (p m)]
  simp only [analyticDiagonalPrimitiveSeries, analyticDiagonalResonanceSeries,
    coordinateEulerSeries, coordinateSeries, coordinateExpansion_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hid := diagonal_multiplier_identity (𝕜 := 𝕜) r lam k
  calc
    1 * coordinateCoefficient (p m) k * (∏ i, x i (k i)) =
        ((lam : 𝕜) * diagonalPrimitiveMultiplier r lam m k +
          (∑ i, (r (k i) : 𝕜)) * diagonalPrimitiveMultiplier r lam m k +
          diagonalResonanceMultiplier r lam m k) *
          coordinateCoefficient (p m) k * (∏ i, x i (k i)) := by rw [← hid]
    _ = _ := by ring

theorem analytic_diagonal_resonance_euler_coefficients
    (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜) (r : Fin n → ℚ) (lam : ℚ)
    (m : ℕ) (x : Fin m → Fin n → 𝕜) :
    coordinateEulerSeries p (diagonalResonanceMultiplier r lam) (fun j => (r j : 𝕜)) m x =
      -(lam : 𝕜) * analyticDiagonalResonanceSeries p r lam m x := by
  simp only [coordinateEulerSeries, analyticDiagonalResonanceSeries, coordinateSeries,
    coordinateExpansion_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [diagonal_resonance_multiplier_euler]
  ring

#print axioms analyticDiagonalPrimitiveSeries_radius_pos
#print axioms analytic_diagonal_coefficient_identity

end Hilbert16.TerminalModels
