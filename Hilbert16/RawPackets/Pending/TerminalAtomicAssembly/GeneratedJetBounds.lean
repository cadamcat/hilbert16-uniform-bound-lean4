import Hilbert16.Blueprint.Matching.Clearing.DemandOrder
import Hilbert16.Blueprint.Matching.Clearing.DerivativeOrder
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder2
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Finite independent jet demand of generated terminal expressions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Hilbert16.Blueprint Hilbert16.TerminalRecords

/-- Coordinate copies preserve the independent primitive jet order. -/
theorem renamed_primitive_order {d d' calls : ℕ} {P : Fin calls → PrimitiveCall d}
    (embed : Fin d ↪ Fin d') (e : TerminalExpression P) :
    (renameExpression embed e).primitiveOrder = e.primitiveOrder := by
  induction e <;> simp_all [renameExpression, TerminalExpression.primitiveOrder] <;> rfl

/-- A primitive partial introduces one additional old independent derivative. -/
theorem primitive_sum_order_le {d calls : ℕ} {P : Fin calls → PrimitiveCall d}
    (j : Fin calls) (word : List (Fin (P j).argumentCount)) (i : Fin d)
    (indices : List (Fin (P j).argumentCount)) :
    (formalPrimitiveSum j word i indices).primitiveOrder ≤ word.length + 1 := by
  induction indices with
  | nil => simp [formalPrimitiveSum, TerminalExpression.primitiveOrder]
  | cons k rest ih =>
      simp only [formalPrimitiveSum, TerminalExpression.primitiveOrder, List.length_cons]
      omega

/-- The analytic chain rule uses the same finite collection of old jets. -/
theorem analytic_sum_order_le {d calls arity N : ℕ} {P : Fin calls → PrimitiveCall d}
    (op : BoundedAnalyticOperation arity)
    (args args' : Fin arity → TerminalExpression P)
    (orders : ∀ k, (args k).primitiveOrder ≤ N)
    (derivativeOrders : ∀ k, (args' k).primitiveOrder ≤ N)
    (indices : List (Fin arity)) :
    (formalAnalyticSum arity op args args' indices).primitiveOrder ≤ N := by
  induction indices with
  | nil => exact Nat.zero_le N
  | cons k rest ih =>
      exact max_le (max_le (Finset.sup_le fun k _ => orders k) (derivativeOrders k)) ih

/-- Formal differentiation increases the old independent jet demand by at
most one, before any graph relation is substituted.
Source: 10-terminal.tex:890–945; 11-counting.tex:704–724,746–768. -/
theorem formal_derivative_order_le {d calls : ℕ} {P : Fin calls → PrimitiveCall d}
    (e : TerminalExpression P) (i : Fin d) :
    (formalDerivative e i).primitiveOrder ≤ e.primitiveOrder + 1 := by
  induction e with
  | constant c => simp [formalDerivative, TerminalExpression.primitiveOrder]
  | coordinate j => simp [formalDerivative, TerminalExpression.primitiveOrder]
  | primitive j word => exact primitive_sum_order_le j word i _
  | affineExponential c a => simp [formalDerivative, TerminalExpression.primitiveOrder]
  | rationalPower j q =>
      simp only [formalDerivative]
      split <;> simp [TerminalExpression.primitiveOrder]
  | add f g ihf ihg =>
      simp only [formalDerivative, TerminalExpression.primitiveOrder]
      omega
  | mul f g ihf ihg =>
      simp only [formalDerivative, TerminalExpression.primitiveOrder]
      omega
  | inv f ih =>
      simp only [formalDerivative, TerminalExpression.primitiveOrder]
      omega
  | analytic arity op args ih =>
      change (formalAnalyticSum arity op args (fun k => formalDerivative (args k) i)
        Finset.univ.toList).primitiveOrder ≤
          Finset.univ.sup (fun k => (args k).primitiveOrder) + 1
      apply analytic_sum_order_le
      · intro k
        exact (Finset.le_sup (f := fun k => (args k).primitiveOrder)
          (Finset.mem_univ k)).trans (Nat.le_succ _)
      · intro k
        exact (ih k).trans (Nat.add_le_add_right
          (Finset.le_sup (f := fun k => (args k).primitiveOrder) (Finset.mem_univ k)) 1)

/-- Generated derivatives retain the explicit sum of the original terminal
order and the derivative depth of their original independent syntax.
Source: 11-counting.tex:704–724,746–768,838–871. -/
theorem compiled_generated_order_le {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (e : OpenSystem.Expression S extra) :
    (compileGenerated E G e).primitiveOrder ≤ E.primitiveOrder + e.derivativeOrder := by
  induction e with
  | constant c => exact Nat.zero_le _
  | coordinate j => exact Nat.zero_le _
  | equation j =>
      exact (renamed_primitive_order (embedOriginal extra) (E.equation j)).le.trans
        ((Finset.le_sup (f := fun k => (E.equation k).primitiveOrder)
          (Finset.mem_univ j)).trans (Nat.le_max_left _ _))
  | margin j =>
      exact (renamed_primitive_order (embedOriginal extra) (E.margin j)).le.trans
        ((Finset.le_sup (f := fun k => (E.margin k).primitiveOrder)
          (Finset.mem_univ j)).trans (Nat.le_max_right _ _))
  | add f g ihf ihg =>
      simp only [compileGenerated, TerminalExpression.primitiveOrder,
        OpenSystem.Expression.derivativeOrder]
      omega
  | mul f g ihf ihg =>
      simp only [compileGenerated, TerminalExpression.primitiveOrder,
        OpenSystem.Expression.derivativeOrder]
      omega
  | inv f ih => exact ih
  | differentiate j f ih =>
      exact (formal_derivative_order_le (compileGenerated E G f) (Fin.castAdd 0 j)).trans
        (by simpa only [OpenSystem.Expression.derivativeOrder, Nat.add_assoc] using
          Nat.add_le_add_right ih 1)

/-- Every actual generated row is covered by the single finite request
already used for the original independent kernel reductions. -/
theorem generated_member_order_le {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (e : OpenSystem.Expression S extra) (member : e ∈ G.equations ++ G.margins) :
    (compileGenerated E G e).primitiveOrder ≤ E.primitiveOrder + G.demandOrder := by
  apply (compiled_generated_order_le E G e).trans
  apply Nat.add_le_add_left
  exact List.le_max_of_le (List.mem_map.mpr ⟨e, member, rfl⟩) le_rfl

end Hilbert16.RawPackets.TerminalAtomicAssembly
