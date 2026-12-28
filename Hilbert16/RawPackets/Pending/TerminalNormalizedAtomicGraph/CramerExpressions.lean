import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphDirection
/-! # Finite Cramer numerators for implicit graph derivatives -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.MatchingSystems

variable {D calls d : ℕ} {P : Fin calls → PrimitiveCall D}

def terminalCramerExpression (A : Fin d → Fin d → TerminalExpression P)
    (b : Fin d → TerminalExpression P) (j : Fin d) : TerminalExpression P :=
  terminalDet (fun r c => if c=j then b r else A r c)

theorem terminalCramerExpression_regular (A : Fin d → Fin d → TerminalExpression P)
    (b : Fin d → TerminalExpression P) (j : Fin d) (z : Space D)
    (hA : ∀ r c, (A r c).RegularAt z) (hb : ∀ r, (b r).RegularAt z) :
    (terminalCramerExpression A b j).RegularAt z := by
  apply regularAt_terminalDet
  intro r c
  by_cases h : c=j <;> simp only [h,ite_true,ite_false] <;> [exact hb r; exact hA r c]

theorem terminalCramerExpression_eval (A : Fin d → Fin d → TerminalExpression P)
    (b : Fin d → TerminalExpression P) (j : Fin d) (z : Space D) :
    (terminalCramerExpression A b j).eval z =
      Matrix.cramer (Matrix.of fun r c => (A r c).eval z) (fun r => (b r).eval z) j := by
  rw [terminalCramerExpression,eval_terminalDet,Matrix.cramer_apply]
  congr 1
  ext r c
  by_cases h : c=j <;> simp [Matrix.updateCol_apply,h]

/-- Cramer's rule solves the actual finite linear derivative equation.
Only the nonzero determinant is divided by. Source: 10-terminal.tex:890–945;
11-counting.tex:742–778. -/
theorem terminalCramer_solution (A : Matrix (Fin d) (Fin d) ℝ) (v b : Space d)
    (hA : A.det ≠ 0) (h : A.mulVec v = b) (j : Fin d) :
    Matrix.cramer A b j * A.det⁻¹ = v j := by
  have hc : Matrix.cramer A (A.mulVec v) = A.det • v := by
    rw [Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
      Matrix.smul_mulVec,Matrix.one_mulVec]
  rw [h] at hc
  have hj := congrFun hc j
  change Matrix.cramer A b j = A.det * v j at hj
  rw [hj,mul_comm A.det (v j),mul_assoc,mul_inv_cancel₀ hA,mul_one]

end Hilbert16.RawPackets
