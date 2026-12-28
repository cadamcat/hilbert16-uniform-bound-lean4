import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestCalculatedSeries
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Retaining calculated polynomial expressions through the current state -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination PacketFormula

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

namespace PacketFormula

open private operation from Hilbert16.CleanRoom.PacketFormula
open private operation_done from Hilbert16.CleanRoom.PacketFormula
open private follow from Hilbert16.CleanRoom.PacketFormula

variable {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}

private theorem actual_operation {S : CurrentState Tag G c d}
    {v : Space (N+K) → ℝ} {spec : PacketCore Tag G N c → Prop} {out : S.Execution}
    (h : operation S v spec = some out) :
    ∃ (Q : PacketCore Tag G N c) (done : Calculation.Done S.cores S.regime v spec Q),
      out = S.append Q done := by
  obtain ⟨Q,done,eq,_⟩ := operation_done h
  exact ⟨Q,done,eq⟩

end PacketFormula

/-- The actual series of each original operand is retained throughout
all intermediate calculations. This invariant does not constrain the
independently chosen rooms or order of their internal raw operands. -/
def Retention.FormulaState (S : CurrentState E.Tag E.F E.b E.d)
    (Z : CurrentState D.Tag D.F D.b D.d) : Prop :=
  ∀ i sign, ((Z.cores (Z.original (p.slot i))).tree.array sign).toHahnSeries =
    p.reindexSeries ((S.cores (S.original i)).tree.array sign).toHahnSeries

theorem Retention.FormulaState.advance {S : CurrentState E.Tag E.F E.b E.d}
    {Z : CurrentState D.Tag D.F D.b D.d} (h : p.FormulaState S Z)
    (old : S.Change) (new : Z.Change) : p.FormulaState old.next new.next := by
  intro i sign
  rw [old.original,new.original,Function.comp_apply,Function.comp_apply,
    CurrentState.Change.kept_tree _ old,CurrentState.Change.kept_tree _ new]
  exact h i sign

/-- Retention of the actual result series of a pair of finished calculations. -/
def Retention.FormulaResult {S : CurrentState E.Tag E.F E.b E.d}
    {Z : CurrentState D.Tag D.F D.b D.d} (old : S.Execution) (new : Z.Execution) : Prop :=
  ∀ sign, ((new.result Z).core.tree.array sign).toHahnSeries =
    p.reindexSeries ((old.result S).core.tree.array sign).toHahnSeries

/-- The original series and the result series are carried through
both next calculation states, independently of their restriction tails. -/
theorem Retention.FormulaResult.after {S : CurrentState E.Tag E.F E.b E.d}
    {Z : CurrentState D.Tag D.F D.b D.d} (old : S.Change) (new : Z.Change)
    {a : old.next.Execution} {b : new.next.Execution} (h : p.FormulaResult a b) :
    p.FormulaResult (.after old a) (.after new b) := h

/-- A direct polynomial node formed on matched operand arrays retains
the exact result series, by the Hahn series ring homomorphism. -/
theorem Retention.formula_polynomial_result {r : ℕ} (f : PacketPolynomial r)
    {X : Fin r → PacketCore E.Tag E.F E.n E.b} {Y : Fin r → PacketCore D.Tag D.F D.n D.b}
    {Q : PacketCore E.Tag E.F E.n E.b} {R : PacketCore D.Tag D.F D.n D.b}
    (old : RootExpression.joint f X Q) (new : RootExpression.joint f Y R)
    (arrays : ∀ i sign, ((Y i).tree.array sign).toHahnSeries =
      p.reindexSeries ((X i).tree.array sign).toHahnSeries) :
    ∀ sign, (R.tree.array sign).toHahnSeries = p.reindexSeries (Q.tree.array sign).toHahnSeries := by
  intro sign
  rw [old.2.2.2.1,new.2.2.2.1]
  exact p.reindexSeries_polynomial _ _ (fun i => arrays i sign) f

/-- The old and new formula states initially carry exactly the
original signed slot arrays. -/
theorem Retention.initial_formulaState {sub : ℕ → ℕ} (same : p.SameStage sub) :
    p.FormulaState (CurrentState.initial E.slots E.anchors) (CurrentState.initial D.slots D.anchors) :=
  fun i sign => arrays.reindexSeries p (same.2.2.2.2 i) sign

/-- Constants, stored operands and polynomial arithmetic retain their
actual signed arrays, even when calculations successively shrink the room. -/
inductive PolynomialFormula {d n m k : ℕ} : PacketFormula d n m k → Prop
  | base (i : Fin d) : PolynomialFormula (.base i)
  | const (z : ℝ) : PolynomialFormula (.const z)
  | add {f g} : PolynomialFormula f → PolynomialFormula g → PolynomialFormula (.add f g)
  | mul {f g} : PolynomialFormula f → PolynomialFormula g → PolynomialFormula (.mul f g)

set_option maxHeartbeats 6000000 in
/-- The recursive evaluation can retain all intermediate restrictions
while transporting the signed arrays of a polynomial formula. -/
theorem Retention.polynomialFormula_result {f : PacketFormula (E.d+1) E.n E.m E.k}
    (poly : PolynomialFormula f) :
    ∀ {S : CurrentState E.Tag E.F E.b E.d} {Z : CurrentState D.Tag D.F D.b D.d},
      p.FormulaState S Z → ∀ {a : S.Execution} {b : Z.Execution},
      PacketFormula.interpretOn E.slots f S = some a →
      PacketFormula.interpretOn D.slots (p.raise f) Z = some b → p.FormulaResult a b := by
  induction poly with
  | base i =>
    intro S Z state a b old new
    change some (S.lookup i) = some a at old
    change some (Z.lookup (p.slot i)) = some b at new
    obtain rfl := Option.some.inj old
    obtain rfl := Option.some.inj new
    exact state i
  | const z =>
    intro S Z state a b old new
    obtain ⟨Q,oldDone,rfl⟩ := actual_operation old
    obtain ⟨R,newDone,rfl⟩ := actual_operation new
    intro sign
    rw [CurrentState.append_result,CurrentState.append_result]
    exact p.formula_polynomial_result (.constant z) oldDone.2.2.2.2 newDone.2.2.2.2
      (fun i => Fin.elim0 i) sign
  | @add f g pf pg hf hg | @mul f g pf pg hf hg =>
    intro S Z state a b old new
    simp only [PacketFormula.interpretOn,Retention.raise,PacketFormula.map] at old new
    obtain ⟨left,hl,rest⟩ := Option.bind_eq_some_iff.mp old
    obtain ⟨right,hr,finish⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨last,hq,eq⟩ := Option.bind_eq_some_iff.mp finish
    cases Option.some.inj eq
    obtain ⟨left',hl',rest'⟩ := Option.bind_eq_some_iff.mp new
    obtain ⟨right',hr',finish'⟩ := Option.bind_eq_some_iff.mp rest'
    obtain ⟨last',hq',eq'⟩ := Option.bind_eq_some_iff.mp finish'
    cases Option.some.inj eq'
    have leftResult := hf state hl hl'
    have rightResult := hg (state.advance p left.change left'.change) hr hr'
    obtain ⟨Q,oldDone,rfl⟩ := actual_operation hq
    obtain ⟨R,newDone,rfl⟩ := actual_operation hq'
    intro sign
    have readLeft : ((right'.change.next.cores (right'.change.keep left'.slot)).tree.array sign).toHahnSeries =
        p.reindexSeries ((right.change.next.cores (right.change.keep left.slot)).tree.array sign).toHahnSeries := by
      rw [CurrentState.Change.kept_tree _ right.change,CurrentState.Change.kept_tree _ right'.change]
      exact leftResult sign
    have readRight := rightResult sign
    change (((right'.change.next.append R newDone).result _).core.tree.array sign).toHahnSeries =
      p.reindexSeries (((right.change.next.append Q oldDone).result _).core.tree.array sign).toHahnSeries
    rw [CurrentState.append_result,CurrentState.append_result]
    apply p.formula_polynomial_result _ oldDone.2.2.2.2.2.2 newDone.2.2.2.2.2.2
    intro i sign'
    fin_cases i
    · change ((right'.change.next.cores (right'.change.keep left'.slot)).tree.array sign').toHahnSeries =
          p.reindexSeries ((right.change.next.cores (right.change.keep left.slot)).tree.array sign').toHahnSeries
      rw [CurrentState.Change.kept_tree _ right.change,CurrentState.Change.kept_tree _ right'.change]
      exact leftResult sign'
    · exact rightResult sign'

#print axioms Retention.FormulaState.advance
#print axioms Retention.polynomialFormula_result

end Hilbert16.CleanRoom
