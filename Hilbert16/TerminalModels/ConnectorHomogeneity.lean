import Hilbert16.TerminalModels.AffinePolynomials
import Hilbert16.TerminalModels.ConnectorHomogeneityStatement
import Hilbert16.TerminalModels.ConnectorKernels
import Hilbert16.TerminalModels.ConnectorNormalization
/-! # Exact radius weights of normalized connector coefficients -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint

theorem affineCoefficient_radius_weight (d : ℕ)
    (c : Fin (d + 1) → Fin (d + 1) → ℝ) (x y sign r : ℝ) (i j : Fin (d + 1)) :
    affineCoefficient d c x y (sign * r ^ 2) r i j =
      affineCoefficient d c x y sign 1 i j * r ^ (2 * (i : ℕ) + (j : ℕ)) := by
  unfold affineCoefficient
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  simp only [affinePowerCoefficient, mul_pow, pow_add, pow_mul, one_pow, mul_one]
  ring

theorem affineCoefficient_constant (d : ℕ)
    (c : Fin (d + 1) → Fin (d + 1) → ℝ) (x y h k : ℝ) :
    affineCoefficient d c x y h k 0 0 = coefficientPolynomial d c x y := by
  simp [affineCoefficient, affinePowerCoefficient, coefficientPolynomial]

theorem normalizedConnector_radius_weight (d : ℕ)
    (clock state : Fin (d + 1) → Fin (d + 1) → ℝ) (x y sign r : ℝ)
    (hv : coefficientPolynomial d clock x y ≠ 0) (q : Fin (connectorDimension d)) :
    normalizedConnectorCoefficients d clock state x y sign r q =
      normalizedConnectorCoefficients d clock state x y sign 1 q *
        r ^ connectorCoefficientWeight d q := by
  classical
  obtain ⟨⟨side, i, j⟩, rfl⟩ := (Fintype.equivFin (ConnectorIndex d)).surjective q
  fin_cases side
  · change normalizedConnectorCoefficients d clock state x y sign r
        (Fintype.equivFin (ConnectorIndex d) (0, i, j)) =
      normalizedConnectorCoefficients d clock state x y sign 1
        (Fintype.equivFin (ConnectorIndex d) (0, i, j)) *
        r ^ connectorCoefficientWeight d (Fintype.equivFin (ConnectorIndex d) (0, i, j))
    rw [normalizedConnector_clock_coefficient, normalizedConnector_clock_coefficient]
    simp only [connectorCoefficientWeight, Equiv.symm_apply_apply]
    by_cases hzero : i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := hzero
      simp [affineCoefficient_constant, hv]
    · simp only [if_neg hzero]
      rw [affineCoefficient_radius_weight]
      simp
      <;> ring
  · change normalizedConnectorCoefficients d clock state x y sign r
        (Fintype.equivFin (ConnectorIndex d) (1, i, j)) =
      normalizedConnectorCoefficients d clock state x y sign 1
        (Fintype.equivFin (ConnectorIndex d) (1, i, j)) *
        r ^ connectorCoefficientWeight d (Fintype.equivFin (ConnectorIndex d) (1, i, j))
    rw [normalizedConnector_state_coefficient, normalizedConnector_state_coefficient,
      affineCoefficient_radius_weight]
    simp only [connectorCoefficientWeight, Equiv.symm_apply_apply]
    simp [pow_add]
    <;> ring

theorem connector_squared_homogeneity_proof : connectorSquaredHomogeneityClaim := by
  intro d clock state x y sign r hv q
  rw [normalizedConnector_radius_weight d clock state x y sign r hv q, mul_pow]
  congr 1
  simp only [← pow_mul, Nat.mul_comm]

#print axioms connector_squared_homogeneity_proof

end Hilbert16.TerminalModels
