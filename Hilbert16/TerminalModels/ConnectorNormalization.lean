import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AffinePolynomials
import Hilbert16.TerminalModels.ConnectorKernels
/-! # Independent normalized coefficient identities for short connectors -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Filter
open scoped Topology

def coefficientPolynomial (d : ℕ) (c : Fin (d + 1) → Fin (d + 1) → ℝ) (s z : ℝ) : ℝ :=
  ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), c i j * s ^ (i : ℕ) * z ^ (j : ℕ)

theorem coefficientPolynomial_scale (d : ℕ)
    (c : Fin (d + 1) → Fin (d + 1) → ℝ) (v s z : ℝ) :
    coefficientPolynomial d (fun i j => v * c i j) s z =
      v * coefficientPolynomial d c s z := by
  unfold coefficientPolynomial
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem coefficientPolynomial_sub (d : ℕ)
    (c c' : Fin (d + 1) → Fin (d + 1) → ℝ) (s z : ℝ) :
    coefficientPolynomial d (fun i j => c i j - c' i j) s z =
      coefficientPolynomial d c s z - coefficientPolynomial d c' s z := by
  simp [coefficientPolynomial, sub_mul, Finset.sum_sub_distrib]

theorem coefficientPolynomial_one (d : ℕ) (s z : ℝ) :
    coefficientPolynomial d (fun i j => if i = 0 ∧ j = 0 then 1 else 0) s z = 1 := by
  classical
  simp [coefficientPolynomial, ite_and]

theorem affineCoefficient_zero_scales (d : ℕ)
    (c : Fin (d + 1) → Fin (d + 1) → ℝ) (x y : ℝ) (i j : Fin (d + 1)) :
    affineCoefficient d c x y 0 0 i j =
      if i = 0 ∧ j = 0 then coefficientPolynomial d c x y else 0 := by
  classical
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      simp [affineCoefficient, affinePowerCoefficient, coefficientPolynomial]
    · have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      simp [affineCoefficient, affinePowerCoefficient, hj, hj']
  · have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [affineCoefficient, affinePowerCoefficient, hi, hi']

/-- The sign and radius remain independent; the clock increment is
`sign * radius^2`, so either physical traversal orientation is admitted. -/
def normalizedConnectorCoefficients (d : ℕ)
    (clock state : Fin (d + 1) → Fin (d + 1) → ℝ) (x y sign radius : ℝ) :
    Space (connectorDimension d) := fun q =>
  let index := (Fintype.equivFin (ConnectorIndex d)).symm q
  let i := index.2.1
  let j := index.2.2
  let v := coefficientPolynomial d clock x y
  if index.1 = 0 then
    v⁻¹ * affineCoefficient d clock x y (sign * radius ^ 2) radius i j -
      (if i = 0 ∧ j = 0 then 1 else 0)
  else (sign * radius / v) * affineCoefficient d state x y (sign * radius ^ 2) radius i j

theorem normalizedConnector_clock_coefficient (d : ℕ)
    (clock state : Fin (d + 1) → Fin (d + 1) → ℝ) (x y sign radius : ℝ)
    (i j : Fin (d + 1)) :
    normalizedConnectorCoefficients d clock state x y sign radius
      (Fintype.equivFin (ConnectorIndex d) (0, i, j)) =
      (coefficientPolynomial d clock x y)⁻¹ *
        affineCoefficient d clock x y (sign * radius ^ 2) radius i j -
          (if i = 0 ∧ j = 0 then 1 else 0) := by
  classical
  simp [normalizedConnectorCoefficients]

theorem normalizedConnector_state_coefficient (d : ℕ)
    (clock state : Fin (d + 1) → Fin (d + 1) → ℝ) (x y sign radius : ℝ)
    (i j : Fin (d + 1)) :
    normalizedConnectorCoefficients d clock state x y sign radius
      (Fintype.equivFin (ConnectorIndex d) (1, i, j)) =
      (sign * radius / coefficientPolynomial d clock x y) *
        affineCoefficient d state x y (sign * radius ^ 2) radius i j := by
  classical
  simp [normalizedConnectorCoefficients]

theorem normalizedConnector_denominator (d : ℕ)
    (clock state : Fin (d + 1) → Fin (d + 1) → ℝ) (x y sign radius s z : ℝ) :
    connectorDenominator d
      (normalizedConnectorCoefficients d clock state x y sign radius, s, fun _ => z) =
      coefficientPolynomial d clock (x + sign * radius ^ 2 * s) (y + radius * z) /
        coefficientPolynomial d clock x y := by
  classical
  unfold connectorDenominator connectorPolynomial
  simp_rw [normalizedConnector_clock_coefficient]
  change 1 + coefficientPolynomial d (fun i j =>
    (coefficientPolynomial d clock x y)⁻¹ *
      affineCoefficient d clock x y (sign * radius ^ 2) radius i j -
        (if i = 0 ∧ j = 0 then 1 else 0)) s z = _
  rw [coefficientPolynomial_sub, coefficientPolynomial_scale, coefficientPolynomial_one]
  have h := affine_polynomial_expansion d clock x y (sign * radius ^ 2) radius s z
  change coefficientPolynomial d clock (x + sign * radius ^ 2 * s) (y + radius * z) =
    coefficientPolynomial d (affineCoefficient d clock x y (sign * radius ^ 2) radius) s z at h
  rw [← h]
  ring

theorem normalizedConnector_numerator (d : ℕ)
    (clock state : Fin (d + 1) → Fin (d + 1) → ℝ) (x y sign radius s z : ℝ) :
    connectorNumerator d
      (normalizedConnectorCoefficients d clock state x y sign radius, s, fun _ => z) =
      (sign * radius / coefficientPolynomial d clock x y) *
        coefficientPolynomial d state (x + sign * radius ^ 2 * s) (y + radius * z) := by
  classical
  unfold connectorNumerator connectorPolynomial
  simp_rw [normalizedConnector_state_coefficient]
  change coefficientPolynomial d (fun i j =>
    (sign * radius / coefficientPolynomial d clock x y) *
      affineCoefficient d state x y (sign * radius ^ 2) radius i j) s z = _
  rw [coefficientPolynomial_scale]
  have h := affine_polynomial_expansion d state x y (sign * radius ^ 2) radius s z
  change coefficientPolynomial d state (x + sign * radius ^ 2 * s) (y + radius * z) =
    coefficientPolynomial d (affineCoefficient d state x y (sign * radius ^ 2) radius) s z at h
  rw [← h]

theorem normalizedConnector_zero_radius (d : ℕ)
    (clock state : Fin (d + 1) → Fin (d + 1) → ℝ) (x y sign : ℝ)
    (hv : coefficientPolynomial d clock x y ≠ 0) :
    normalizedConnectorCoefficients d clock state x y sign 0 = 0 := by
  classical
  funext q
  obtain ⟨⟨side, i, j⟩, rfl⟩ := (Fintype.equivFin (ConnectorIndex d)).surjective q
  fin_cases side
  · change normalizedConnectorCoefficients d clock state x y sign 0
      (Fintype.equivFin (ConnectorIndex d) (0, i, j)) = 0
    rw [normalizedConnector_clock_coefficient d clock state x y sign 0 i j]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
      affineCoefficient_zero_scales]
    split_ifs <;> simp [hv]
  · change normalizedConnectorCoefficients d clock state x y sign 0
      (Fintype.equivFin (ConnectorIndex d) (1, i, j)) = 0
    rw [normalizedConnector_state_coefficient d clock state x y sign 0 i j]
    simp

theorem normalizedConnector_continuous_radius (d : ℕ)
    (clock state : Fin (d + 1) → Fin (d + 1) → ℝ) (x y sign : ℝ) :
    Continuous (normalizedConnectorCoefficients d clock state x y sign) := by
  classical
  apply continuous_pi
  intro q
  dsimp [normalizedConnectorCoefficients]
  split_ifs <;> unfold affineCoefficient affinePowerCoefficient <;> fun_prop

/-- The coefficient tuple tends to the zero numerator and constant-one
denominator at any fixed nonsingular physical base point. -/
theorem normalizedConnector_tendsto_zero (d : ℕ)
    (clock state : Fin (d + 1) → Fin (d + 1) → ℝ) (x y sign : ℝ)
    (hv : coefficientPolynomial d clock x y ≠ 0) :
    Tendsto (normalizedConnectorCoefficients d clock state x y sign) (𝓝 0) (𝓝 0) := by
  convert (normalizedConnector_continuous_radius d clock state x y sign).continuousAt.tendsto using 1
  rw [normalizedConnector_zero_radius d clock state x y sign hv]

#print axioms normalizedConnector_denominator
#print axioms normalizedConnector_numerator
#print axioms normalizedConnector_tendsto_zero

end Hilbert16.TerminalModels
