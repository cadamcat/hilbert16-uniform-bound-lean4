import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
/-! # First integrals and local analytic expressions for constant scalar states -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A vanishing scalar state field is an actual first integral on the whole
open physical piece. Source: 09-subdivision.tex:749–757. -/
theorem constant_scalar_first_integral {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A)
    (hzero : ∀ x ∈ P.region,
      P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0)
    (p : Space a) (z : Plane) (hz : Fin.append p (planeCoordinates z) ∈ P.region) :
    fderiv ℝ (fun w : Plane => (P.coordinate (Fin.append p (planeCoordinates w))).2) z
      ((A.field p).toFun z) = 0 := by
  have heq := P.field_identity p z hz
  have hscalar := hzero (Fin.append p (planeCoordinates z)) hz
  simp only [Fin.append_left] at hscalar
  dsimp only at heq
  rw [hscalar, mul_zero] at heq
  exact (mul_eq_zero.mp heq).resolve_left (ne_of_gt (P.positive_clock _ hz))

/-- Every joint analytic germ is itself a permitted bounded analytic
operation after choosing a smaller ball. Its coordinate evaluation is a
literal regular terminal expression. Source: 11-counting.tex:315–430. -/
theorem analytic_germ_terminal_expression {n : ℕ} (f : Space n → ℝ)
    (c : Space n) (hf : AnalyticAt ℝ f c) :
    ∃ op : BoundedAnalyticOperation n, op.center = c ∧ op.value = f ∧
      ∀ x ∈ Metric.ball c op.radius,
        (TerminalExpression.analytic n op
          (fun j => TerminalExpression.coordinate (P := fun j : Fin 0 => Fin.elim0 j) j)).eval x = f x ∧
        (TerminalExpression.analytic n op
          (fun j => TerminalExpression.coordinate (P := fun j : Fin 0 => Fin.elim0 j) j)).RegularAt x := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  let op : BoundedAnalyticOperation n := {
    center := c
    radius := ε / 2
    radius_positive := half_pos hε
    value := f
    analytic := by
      intro x hx
      apply hball
      have heq : 2 * (ε / 2) = ε := by ring
      simpa only [heq] using hx }
  refine ⟨op, rfl, rfl, ?_⟩
  intro x hx
  exact ⟨rfl, ⟨fun _ => trivial, hx⟩⟩

#print axioms constant_scalar_first_integral
#print axioms analytic_germ_terminal_expression

end Hilbert16.TerminalModels
