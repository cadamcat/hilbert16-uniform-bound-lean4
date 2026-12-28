import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalModels.ConnectorExpressions
import Hilbert16.TerminalModels.ConnectorKernels
import Hilbert16.TerminalModels.ConnectorNormalization
import Hilbert16.TerminalModels.ConnectorPresentation
import Hilbert16.TerminalModels.ConnectorPresentations
import Hilbert16.TerminalModels.FieldCoordinates
import Hilbert16.TerminalModels.LiteralArithmetic
/-! # Independent physical coordinates in connector expression formulas -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint

variable {D : ℕ}

def connectorClockExpression (d : ℕ) (horizontal : Bool)
    (slot : Fin (connectorDimension d + 4) → Fin D) (right : Bool) : EmptyTerminalExpression D :=
  .coordinate (slot (Fin.natAdd (connectorDimension d)
    (if right then (if horizontal then 2 else 3) else (if horizontal then 0 else 1))))

def connectorArrayExpression (d : ℕ) (horizontal state : Bool)
    (slot : Fin (connectorDimension d + 4) → Fin D) (i j : Fin (d + 1)) : EmptyTerminalExpression D :=
  if horizontal then .coordinate (slot (Fin.castAdd 4
    (Fintype.equivFin (ConnectorIndex d) ((if state then 1 else 0), i, j))))
  else .coordinate (slot (Fin.castAdd 4
    (Fintype.equivFin (ConnectorIndex d) ((if state then 0 else 1), j, i))))

def connectorDeltaExpression (d : ℕ) (horizontal : Bool)
    (slot : Fin (connectorDimension d + 4) → Fin D) : EmptyTerminalExpression D :=
  Literal.sub (connectorClockExpression d horizontal slot true) (connectorClockExpression d horizontal slot false)

def connectorVelocityExpression (d : ℕ) (horizontal : Bool)
    (slot : Fin (connectorDimension d + 4) → Fin D) : EmptyTerminalExpression D :=
  polynomialExpression d (connectorArrayExpression d horizontal false slot)
    (connectorClockExpression d horizontal slot false) (connectorClockExpression d (!horizontal) slot false)

def connectorCoefficientExpression (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (slot : Fin (connectorDimension d + 4) → Fin D) (radius : EmptyTerminalExpression D)
    (j : Fin (connectorDimension d)) : EmptyTerminalExpression D :=
  normalizedConnectorExpression d (connectorArrayExpression d horizontal false slot)
    (connectorArrayExpression d horizontal true slot)
    (connectorClockExpression d horizontal slot false) (connectorClockExpression d (!horizontal) slot false)
    (.constant sign) radius j

@[simp] theorem connectorClockExpression_eval (d : ℕ) (horizontal : Bool)
    (slot : Fin (connectorDimension d + 4) → Fin D) (right : Bool) (z : Space D) :
    (connectorClockExpression d horizontal slot right).eval z =
      physicalClock horizontal ((if right then rightEndpoint else leftEndpoint)
        (connectorEndpoints d (fun j => z (slot j)))) := by
  cases right <;> cases horizontal <;> rfl

@[simp] theorem connectorArrayExpression_clock_eval (d : ℕ) (horizontal : Bool)
    (slot : Fin (connectorDimension d + 4) → Fin D) (i j : Fin (d + 1)) (z : Space D) :
    (connectorArrayExpression d horizontal false slot i j).eval z =
      clockCoefficientArray d (connectorParameters d (fun k => z (slot k))) horizontal i j := by
  cases horizontal <;> rfl

@[simp] theorem connectorArrayExpression_state_eval (d : ℕ) (horizontal : Bool)
    (slot : Fin (connectorDimension d + 4) → Fin D) (i j : Fin (d + 1)) (z : Space D) :
    (connectorArrayExpression d horizontal true slot i j).eval z =
      stateCoefficientArray d (connectorParameters d (fun k => z (slot k))) horizontal i j := by
  cases horizontal <;> rfl

@[simp] theorem connectorDeltaExpression_eval (d : ℕ) (horizontal : Bool)
    (slot : Fin (connectorDimension d + 4) → Fin D) (z : Space D) :
    (connectorDeltaExpression d horizontal slot).eval z = connectorDelta d horizontal (fun j => z (slot j)) := by
  simp [connectorDeltaExpression, connectorDelta, connectorLeftClock]

@[simp] theorem connectorVelocityExpression_eval (d : ℕ) (horizontal : Bool)
    (slot : Fin (connectorDimension d + 4) → Fin D) (z : Space D) :
    (connectorVelocityExpression d horizontal slot).eval z = connectorVelocity d horizontal (fun j => z (slot j)) := by
  simp [connectorVelocityExpression, connectorVelocity, connectorLeftClock, connectorLeftState]

@[simp] theorem connectorCoefficientExpression_eval (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (slot : Fin (connectorDimension d + 4) → Fin D) (radius : EmptyTerminalExpression D)
    (j : Fin (connectorDimension d)) (z : Space D) :
    (connectorCoefficientExpression d horizontal sign slot radius j).eval z =
      normalizedConnectorCoefficients d
        (clockCoefficientArray d (connectorParameters d (fun k => z (slot k))) horizontal)
        (stateCoefficientArray d (connectorParameters d (fun k => z (slot k))) horizontal)
        (connectorLeftClock d horizontal (fun k => z (slot k)))
        (connectorLeftState d horizontal (fun k => z (slot k))) sign (radius.eval z) j := by
  simp [connectorCoefficientExpression, connectorLeftClock, connectorLeftState, TerminalExpression.eval]

theorem connectorArrayExpression_regular (d : ℕ) (horizontal state : Bool)
    (slot : Fin (connectorDimension d + 4) → Fin D) (i j : Fin (d + 1)) (z : Space D) :
    (connectorArrayExpression d horizontal state slot i j).RegularAt z := by
  cases horizontal <;> trivial

theorem connectorVelocityExpression_regular (d : ℕ) (horizontal : Bool)
    (slot : Fin (connectorDimension d + 4) → Fin D) (z : Space D) :
    (connectorVelocityExpression d horizontal slot).RegularAt z :=
  polynomialExpression_regular d _ _ _ z (fun i j => connectorArrayExpression_regular d horizontal false slot i j z)
    trivial trivial

theorem connectorCoefficientExpression_regular (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (slot : Fin (connectorDimension d + 4) → Fin D) (radius : EmptyTerminalExpression D)
    (j : Fin (connectorDimension d)) (z : Space D) (hr : radius.RegularAt z)
    (hv : connectorVelocity d horizontal (fun k => z (slot k)) ≠ 0) :
    (connectorCoefficientExpression d horizontal sign slot radius j).RegularAt z := by
  apply normalizedConnectorExpression_regular
  · intro i j; exact connectorArrayExpression_regular d horizontal false slot i j z
  · intro i j; exact connectorArrayExpression_regular d horizontal true slot i j z
  · trivial
  · trivial
  · trivial
  · exact hr
  · simpa [connectorVelocity, connectorLeftClock, connectorLeftState] using hv

end Hilbert16.TerminalModels
