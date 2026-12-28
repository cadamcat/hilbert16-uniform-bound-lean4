import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls2
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.GeneratedExpressions
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Original primitive calls in generated differential expressions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Hilbert16.Blueprint Hilbert16.TerminalRecords

/-- Coordinate renaming preserves the literal indices of the primitive calls. -/
theorem renamed_used_calls {d d' calls : ℕ} {P : Fin calls → PrimitiveCall d}
    (embed : Fin d ↪ Fin d') (e : TerminalExpression P) :
    (renameExpression embed e).usedCalls = e.usedCalls := by
  classical
  induction e <;> simp_all [renameExpression, TerminalExpression.usedCalls]

/-- Differentiating a primitive uses higher jets of the same primitive. -/
theorem primitive_sum_used_calls_subset {d calls : ℕ} {P : Fin calls → PrimitiveCall d}
    (j : Fin calls) (word : List (Fin (P j).argumentCount)) (i : Fin d)
    (indices : List (Fin (P j).argumentCount)) :
    (formalPrimitiveSum j word i indices).usedCalls ⊆ {j} := by
  classical
  induction indices with
  | nil => exact Finset.empty_subset _
  | cons k rest ih =>
      simpa only [formalPrimitiveSum, TerminalExpression.usedCalls, Finset.empty_union] using
        Finset.union_subset (Finset.Subset.refl {j}) ih

/-- Each analytic chain-rule term uses only calls from its arguments and
their formal derivatives. -/
theorem analytic_sum_used_calls_subset {d calls arity : ℕ}
    {P : Fin calls → PrimitiveCall d} (op : BoundedAnalyticOperation arity)
    (args args' : Fin arity → TerminalExpression P) (used : Finset (Fin calls))
    (arguments : ∀ k, (args k).usedCalls ⊆ used)
    (derivatives : ∀ k, (args' k).usedCalls ⊆ used)
    (indices : List (Fin arity)) :
    (formalAnalyticSum arity op args args' indices).usedCalls ⊆ used := by
  classical
  have allArguments : Finset.univ.biUnion (fun k => (args k).usedCalls) ⊆ used := by
    intro j hj
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hj
    exact arguments k hk
  induction indices with
  | nil => exact Finset.empty_subset _
  | cons k rest ih =>
      exact Finset.union_subset (Finset.union_subset allArguments (derivatives k)) ih

/-- Formal differentiation keeps every primitive call within the original
finite syntax, before any graph equation is substituted.
Source: 10-terminal.tex:890–945; 11-counting.tex:704–724,746–768. -/
theorem formal_derivative_used_calls_subset {d calls : ℕ} {P : Fin calls → PrimitiveCall d}
    (e : TerminalExpression P) (i : Fin d) :
    (formalDerivative e i).usedCalls ⊆ e.usedCalls := by
  classical
  induction e with
  | constant c => simp [formalDerivative, TerminalExpression.usedCalls]
  | coordinate j => simp [formalDerivative, TerminalExpression.usedCalls]
  | primitive j word => exact primitive_sum_used_calls_subset j word i _
  | affineExponential c coefficient => simp [formalDerivative, TerminalExpression.usedCalls]
  | rationalPower j q =>
      simp only [formalDerivative]
      split <;> simp [TerminalExpression.usedCalls]
  | add f g ihf ihg =>
      exact Finset.union_subset (ihf.trans Finset.subset_union_left)
        (ihg.trans Finset.subset_union_right)
  | mul f g ihf ihg =>
      exact Finset.union_subset
        (Finset.union_subset (ihf.trans Finset.subset_union_left) Finset.subset_union_right)
        (Finset.union_subset Finset.subset_union_left (ihg.trans Finset.subset_union_right))
  | inv f ih =>
      simpa only [formalDerivative, TerminalExpression.usedCalls,
        Finset.empty_union, Finset.union_self] using
          Finset.union_subset ih (Finset.Subset.refl f.usedCalls)
  | analytic arity op args ih =>
      change (formalAnalyticSum arity op args (fun k => formalDerivative (args k) i)
        Finset.univ.toList).usedCalls ⊆ Finset.univ.biUnion (fun k => (args k).usedCalls)
      apply analytic_sum_used_calls_subset
      · intro k j hj
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hj⟩
      · intro k j hj
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ih k hj⟩

/-- Every generated differential expression uses primitive calls from the
original equations and margins, with the same call indices and libraries.
Source: 11-counting.tex:704–724,746–768. -/
theorem compiled_generated_used_calls_subset {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (e : OpenSystem.Expression S extra) :
    (compileGenerated E G e).usedCalls ⊆ E.usedCalls := by
  classical
  induction e with
  | constant c => exact Finset.empty_subset _
  | coordinate j => exact Finset.empty_subset _
  | equation i =>
      intro j hj
      have original : j ∈ (E.equation i).usedCalls := by
        change j ∈ (renameExpression (embedOriginal extra) (E.equation i)).usedCalls at hj
        simpa only [renamed_used_calls (embedOriginal extra) (E.equation i)] using hj
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, original⟩)
  | margin i =>
      intro j hj
      have original : j ∈ (E.margin i).usedCalls := by
        change j ∈ (renameExpression (embedOriginal extra) (E.margin i)).usedCalls at hj
        simpa only [renamed_used_calls (embedOriginal extra) (E.margin i)] using hj
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, original⟩)
  | add f g ihf ihg => exact Finset.union_subset ihf ihg
  | mul f g ihf ihg => exact Finset.union_subset ihf ihg
  | inv f ih => exact ih
  | differentiate j f ih =>
      exact (formal_derivative_used_calls_subset (compileGenerated E G f) (Fin.castAdd 0 j)).trans ih

/-- The complete original and generated equation/margin collection is
covered by the original finite call family.
Source: 11-counting.tex:704–724,746–768,838–871. -/
theorem generated_expressions_used_calls_subset {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra) :
    ∀ i, (generatedExpressions E G i).usedCalls ⊆ E.usedCalls := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · simpa only [generatedExpressions, Fin.addCases_left] using
      compiled_generated_used_calls_subset E G (sourceEquation G i)
  · simpa only [generatedExpressions, Fin.addCases_right] using
      compiled_generated_used_calls_subset E G (sourceMargin G i)

/-- The original total-zero sequence supplies independent admission for
every call occurring in a generated residual or margin.
Source: 11-counting.tex:704–750. -/
theorem generated_used_call_admission {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a+n+extra)) (hzero : ∀ q, sequence q ∈ G.zeros) :
    ∀ i j, j ∈ (generatedExpressions E G i).usedCalls →
      j ∈ E.usedCalls ∧ ∀ q,
        (E.call j).arguments (S.original extra (sequence q)) ∈ (E.call j).primitive.kernel.domain := by
  intro i j hj
  have original := generated_expressions_used_calls_subset E G i hj
  exact ⟨original, kernelArgumentRegular_proof E G sequence hzero j original⟩

end Hilbert16.RawPackets.TerminalAtomicAssembly
