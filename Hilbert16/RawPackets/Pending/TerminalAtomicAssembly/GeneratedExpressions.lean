import Hilbert16.Blueprint.Matching.Clearing.DemandOrder
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.OrdinaryLimits
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.GeneratedJetBounds
/-! # Actual generated differential residuals supply the atomic compiler -/

noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalRecords
open scoped Topology

/-- Original equations and every additional generated equation remain rows. -/
def sourceEquation {a n m extra : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) :
    Fin (m + G.equations.length) → OpenSystem.Expression S extra :=
  Fin.addCases OpenSystem.Expression.equation G.equations.get

/-- Original strict margins and every additional generated margin remain rows. -/
def sourceMargin {a n m extra : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) :
    Fin (S.marginCount + G.margins.length) → OpenSystem.Expression S extra :=
  Fin.addCases OpenSystem.Expression.margin G.margins.get

/-- Every original and generated residual is compiled before any kernel
graph tie is substituted. The empty final block is the retained coordinate
convention of the independent differential compiler.
Source: 10-terminal.tex:890–945; 11-counting.tex:704–724,746–768. -/
def generatedExpressions {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra) :
    Fin ((m + G.equations.length) + (S.marginCount + G.margins.length)) →
      TerminalExpression (renamedCalls extra E) :=
  Fin.addCases (fun i => compileGenerated E G (sourceEquation G i))
    (fun i => compileGenerated E G (sourceMargin G i))

theorem source_equation_regular {a n m extra : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) (x : Space (a+n+extra)) (hx : x ∈ G.domain)
    (i : Fin (m + G.equations.length)) : (sourceEquation G i).RegularAt x := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [sourceEquation, Fin.addCases_left]
    trivial
  · simpa only [sourceEquation, Fin.addCases_right] using
      hx.2.1 _ (List.get_mem G.equations j)

theorem source_margin_regular_positive {a n m extra : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) (x : Space (a+n+extra)) (hx : x ∈ G.domain)
    (i : Fin (S.marginCount + G.margins.length)) :
    (sourceMargin G i).RegularAt x ∧ 0 < (sourceMargin G i).eval x := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [sourceMargin, Fin.addCases_left]
    exact ⟨trivial, S.margin_positive _ hx.1 j⟩
  · simpa only [sourceMargin, Fin.addCases_right] using
      hx.2.2 _ (List.get_mem G.margins j)

/-- The compiled equation rows define exactly the original generated zero
set on its retained open domain, including all differentiated residuals.
Source: 11-counting.tex:704–724,746–768. -/
theorem source_equations_zero_iff {a n m extra : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) (x : Space (a+n+extra)) :
    (x ∈ G.domain ∧ ∀ i, (sourceEquation G i).eval x = 0) ↔ x ∈ G.zeros := by
  constructor
  · rintro ⟨hx, zero⟩
    refine ⟨hx, ?_, ?_⟩
    · funext j
      simpa only [sourceEquation, Fin.addCases_left, OpenSystem.Expression.eval, Pi.zero_apply] using
        zero (Fin.castAdd G.equations.length j)
    · intro e he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
      simpa only [sourceEquation, Fin.addCases_right] using zero (Fin.natAdd m j)
  · rintro ⟨hx, originalZero, generatedZero⟩
    refine ⟨hx, Fin.addCases (fun j => ?_) (fun j => ?_)⟩
    · simpa only [sourceEquation, Fin.addCases_left, OpenSystem.Expression.eval, Pi.zero_apply] using
        congrFun originalZero j
    · simpa only [sourceEquation, Fin.addCases_right] using
        generatedZero _ (List.get_mem G.equations j)

/-- The actual independent generated domain supplies every regularity
guard of the finite terminal compilation. -/
theorem generated_expressions_regular {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (z : Space ((a+n+extra)+0)) (hz : projCombined z ∈ G.domain) :
    ∀ i, (generatedExpressions E G i).RegularAt z := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_)
  · simpa only [generatedExpressions, Fin.addCases_left] using
      (compileGenerated_forward E G _ z hz (source_equation_regular G _ hz j)).2
  · simpa only [generatedExpressions, Fin.addCases_right] using
      (compileGenerated_forward E G _ z hz (source_margin_regular_positive G _ hz j).1).2

/-- The complete finite syntax uses the same original independent jet
request as the per-kernel reductions. No order depends on a sequence term.
Source: 11-counting.tex:704–724,746–768,838–871. -/
theorem generated_expressions_order_le {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra) :
    ∀ i, (generatedExpressions E G i).primitiveOrder ≤ E.primitiveOrder + G.demandOrder := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · simp only [generatedExpressions, Fin.addCases_left]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [sourceEquation, Fin.addCases_left]
      exact (compiled_generated_order_le E G (.equation j)).trans
        (Nat.add_le_add_left (Nat.zero_le _) _)
    · simp only [sourceEquation, Fin.addCases_right]
      exact generated_member_order_le E G _ (List.mem_append_left _ (List.get_mem _ _))
  · simp only [generatedExpressions, Fin.addCases_right]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [sourceMargin, Fin.addCases_left]
      exact (compiled_generated_order_le E G (.margin j)).trans
        (Nat.add_le_add_left (Nat.zero_le _) _)
    · simp only [sourceMargin, Fin.addCases_right]
      exact generated_member_order_le E G _ (List.mem_append_right _ (List.get_mem _ _))

end Hilbert16.RawPackets.TerminalAtomicAssembly
