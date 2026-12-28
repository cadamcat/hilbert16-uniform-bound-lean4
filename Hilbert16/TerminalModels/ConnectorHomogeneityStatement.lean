import Hilbert16.TerminalModels.ConnectorKernels
import Hilbert16.TerminalModels.ConnectorNormalization
/-! # Squared monomial weights of normalized polynomial coefficients -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint

def connectorCoefficientWeight (d : ℕ) (q : Fin (connectorDimension d)) : ℕ :=
  let index := (Fintype.equivFin (ConnectorIndex d)).symm q
  2 * (index.2.1 : ℕ) + (index.2.2 : ℕ) + if index.1 = 0 then 0 else 1

/-- Squared normalized coefficients are rational expressions in the
positive squared radius, with no square root in their strict margins.
Source: 11-counting.tex:315–338. -/
def connectorSquaredHomogeneityClaim : Prop :=
  ∀ (d : ℕ) (clock state : Fin (d + 1) → Fin (d + 1) → ℝ)
    (x y sign r : ℝ), coefficientPolynomial d clock x y ≠ 0 →
    ∀ q : Fin (connectorDimension d),
      (normalizedConnectorCoefficients d clock state x y sign r q) ^ 2 =
        (normalizedConnectorCoefficients d clock state x y sign 1 q) ^ 2 *
          (r ^ 2) ^ connectorCoefficientWeight d q

end Hilbert16.TerminalModels
