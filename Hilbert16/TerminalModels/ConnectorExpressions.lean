import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalModels.AffinePolynomials
import Hilbert16.TerminalModels.ConnectorKernels
import Hilbert16.TerminalModels.ConnectorNormalization
import Hilbert16.TerminalModels.LiteralArithmetic
/-! # Literal polynomial coefficient formulas for ordinary connectors -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint

variable {D calls : ℕ} {P : Fin calls → PrimitiveCall D}

def polynomialExpression (d : ℕ)
    (c : Fin (d + 1) → Fin (d + 1) → TerminalExpression P)
    (x y : TerminalExpression P) : TerminalExpression P :=
  Literal.sum fun i => Literal.sum fun j =>
    .mul (.mul (c i j) (Literal.pow x i)) (Literal.pow y j)

@[simp] theorem polynomialExpression_eval (d : ℕ)
    (c : Fin (d + 1) → Fin (d + 1) → TerminalExpression P)
    (x y : TerminalExpression P) (z : Space D) :
    (polynomialExpression d c x y).eval z =
      coefficientPolynomial d (fun i j => (c i j).eval z) (x.eval z) (y.eval z) := by
  simp [polynomialExpression, TerminalExpression.eval, coefficientPolynomial]

theorem polynomialExpression_regular (d : ℕ)
    (c : Fin (d + 1) → Fin (d + 1) → TerminalExpression P)
    (x y : TerminalExpression P) (z : Space D)
    (hc : ∀ i j, (c i j).RegularAt z) (hx : x.RegularAt z) (hy : y.RegularAt z) :
    (polynomialExpression d c x y).RegularAt z := by
  apply Literal.regular_sum
  intro i
  apply Literal.regular_sum
  intro j
  exact ⟨⟨hc i j, Literal.regular_pow x i z hx⟩, Literal.regular_pow y j z hy⟩

def affinePowerExpression (m i : ℕ) (x h : TerminalExpression P) : TerminalExpression P :=
  .mul (.mul (.constant (m.choose i : ℝ)) (Literal.pow x (m - i))) (Literal.pow h i)

@[simp] theorem affinePowerExpression_eval (m i : ℕ) (x h : TerminalExpression P) (z : Space D) :
    (affinePowerExpression m i x h).eval z = affinePowerCoefficient m i (x.eval z) (h.eval z) := by
  simp [affinePowerExpression, TerminalExpression.eval, affinePowerCoefficient]

theorem affinePowerExpression_regular (m i : ℕ) (x h : TerminalExpression P) (z : Space D)
    (hx : x.RegularAt z) (hh : h.RegularAt z) :
    (affinePowerExpression m i x h).RegularAt z :=
  ⟨⟨trivial, Literal.regular_pow x (m - i) z hx⟩, Literal.regular_pow h i z hh⟩

def affineCoefficientExpression (d : ℕ)
    (c : Fin (d + 1) → Fin (d + 1) → TerminalExpression P)
    (x y h k : TerminalExpression P) (i j : Fin (d + 1)) : TerminalExpression P :=
  Literal.sum fun m => Literal.sum fun n =>
    .mul (.mul (c m n) (affinePowerExpression m i x h)) (affinePowerExpression n j y k)

@[simp] theorem affineCoefficientExpression_eval (d : ℕ)
    (c : Fin (d + 1) → Fin (d + 1) → TerminalExpression P)
    (x y h k : TerminalExpression P) (i j : Fin (d + 1)) (z : Space D) :
    (affineCoefficientExpression d c x y h k i j).eval z =
      affineCoefficient d (fun m n => (c m n).eval z) (x.eval z) (y.eval z) (h.eval z) (k.eval z) i j := by
  simp [affineCoefficientExpression, TerminalExpression.eval, affineCoefficient]

theorem affineCoefficientExpression_regular (d : ℕ)
    (c : Fin (d + 1) → Fin (d + 1) → TerminalExpression P)
    (x y h k : TerminalExpression P) (i j : Fin (d + 1)) (z : Space D)
    (hc : ∀ m n, (c m n).RegularAt z) (hx : x.RegularAt z) (hy : y.RegularAt z)
    (hh : h.RegularAt z) (hk : k.RegularAt z) :
    (affineCoefficientExpression d c x y h k i j).RegularAt z := by
  apply Literal.regular_sum
  intro m
  apply Literal.regular_sum
  intro n
  exact ⟨⟨hc m n, affinePowerExpression_regular m i x h z hx hh⟩,
    affinePowerExpression_regular n j y k z hy hk⟩

def normalizedConnectorExpression (d : ℕ)
    (clock state : Fin (d + 1) → Fin (d + 1) → TerminalExpression P)
    (x y sign radius : TerminalExpression P) (q : Fin (connectorDimension d)) : TerminalExpression P :=
  let index := (Fintype.equivFin (ConnectorIndex d)).symm q
  let v := polynomialExpression d clock x y
  let h := TerminalExpression.mul sign (Literal.pow radius 2)
  if index.1 = 0 then
    Literal.sub (.mul (.inv v) (affineCoefficientExpression d clock x y h radius index.2.1 index.2.2))
      (.constant (if index.2.1 = 0 ∧ index.2.2 = 0 then 1 else 0))
  else .mul (.mul (.mul sign radius) (.inv v))
    (affineCoefficientExpression d state x y h radius index.2.1 index.2.2)

@[simp] theorem normalizedConnectorExpression_eval (d : ℕ)
    (clock state : Fin (d + 1) → Fin (d + 1) → TerminalExpression P)
    (x y sign radius : TerminalExpression P) (q : Fin (connectorDimension d)) (z : Space D) :
    (normalizedConnectorExpression d clock state x y sign radius q).eval z =
      normalizedConnectorCoefficients d (fun i j => (clock i j).eval z)
        (fun i j => (state i j).eval z) (x.eval z) (y.eval z) (sign.eval z) (radius.eval z) q := by
  classical
  dsimp only [normalizedConnectorExpression, normalizedConnectorCoefficients]
  split_ifs <;> simp [TerminalExpression.eval, div_eq_mul_inv]

theorem normalizedConnectorExpression_regular (d : ℕ)
    (clock state : Fin (d + 1) → Fin (d + 1) → TerminalExpression P)
    (x y sign radius : TerminalExpression P) (q : Fin (connectorDimension d)) (z : Space D)
    (hc : ∀ i j, (clock i j).RegularAt z) (hs : ∀ i j, (state i j).RegularAt z)
    (hx : x.RegularAt z) (hy : y.RegularAt z) (hsgn : sign.RegularAt z) (hr : radius.RegularAt z)
    (hv : coefficientPolynomial d (fun i j => (clock i j).eval z) (x.eval z) (y.eval z) ≠ 0) :
    (normalizedConnectorExpression d clock state x y sign radius q).RegularAt z := by
  classical
  have hvreg : (polynomialExpression d clock x y).RegularAt z :=
    polynomialExpression_regular d clock x y z hc hx hy
  have hvinv : (TerminalExpression.inv (polynomialExpression d clock x y)).RegularAt z :=
    ⟨hvreg, by simpa only [polynomialExpression_eval] using hv⟩
  have hh : (TerminalExpression.mul sign (Literal.pow radius 2)).RegularAt z :=
    ⟨hsgn, Literal.regular_pow radius 2 z hr⟩
  dsimp only [normalizedConnectorExpression]
  split
  · exact ⟨⟨hvinv, affineCoefficientExpression_regular d clock x y _ radius _ _ z hc hx hy hh hr⟩,
      trivial, trivial⟩
  · exact ⟨⟨⟨hsgn, hr⟩, hvinv⟩,
      affineCoefficientExpression_regular d state x y _ radius _ _ z hs hx hy hh hr⟩

#print axioms normalizedConnectorExpression_eval
#print axioms normalizedConnectorExpression_regular

end Hilbert16.TerminalModels
