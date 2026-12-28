import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteOperations
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Store
/-! # Reading a finite formula on its prepared products -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.PacketFormula

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {A : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

namespace PreparedState

variable {S T U : PreparedState LaterWords Y A}

/-- A later product reads the same old fields at their retained slots
throughout its own room. Source: `04-calculus.tex:223–241,623–652`. -/
structure Retains (S T : PreparedState LaterWords Y A) where
  index : Fin (S.count + 1) → Fin (T.count + 1)
  domain : (T.fields 0).core.realDomain ⊆ (S.fields 0).core.realDomain
  values : ∀ i, EqOn (T.fields (index i)).value (S.fields i).value (T.fields 0).core.realDomain

def Retains.refl (S : PreparedState LaterWords Y A) : S.Retains S :=
  ⟨id, subset_rfl, fun _ _ _ => rfl⟩

def Retains.trans (old : S.Retains T) (new : T.Retains U) : S.Retains U :=
  ⟨new.index ∘ old.index, new.domain.trans old.domain,
    fun i _ hx => (new.values (old.index i) hx).trans (old.values i (new.domain hx))⟩

theorem Retains.read {v : Space (n + k) → ℝ} (change : S.Retains T) (i : Fin (S.count + 1))
    (old : EqOn (S.fields i).value v (S.fields 0).core.realDomain) :
    EqOn (T.fields (change.index i)).value v (T.fields 0).core.realDomain :=
  fun _ hx => (change.values i hx).trans (old (change.domain hx))

/-- The result has a selected slot in the last product of the calculation. -/
structure Reading (S : PreparedState LaterWords Y A) (v : Space (n + k) → ℝ) where
  next : PreparedState LaterWords Y A
  change : S.Retains next
  slot : Fin (next.count + 1)
  value : EqOn (next.fields slot).value v (next.fields 0).core.realDomain

def Reading.after {v : Space (n + k) → ℝ} (before : S.Retains T) (out : T.Reading v) : S.Reading v :=
  ⟨out.next, before.trans out.change, out.slot, out.value⟩

/-- A formation rule has computed its prescribed formal operation and
the prepared record of its actual append.
Source: `04-calculus.tex:185–241,407–432,623–652`. -/
def CanAppend (S : PreparedState LaterWords Y A) (v : Space (n + k) → ℝ)
    (spec : PacketCore Tag F n b → Prop) : Prop :=
  ∃ (Q : PacketCore Tag F n b),
    Calculation.RouteOperationDone LaterWords (fun i => (S.fields i).core) S.regime v spec Q ∧
    ∃ inside : ∀ i, Inside (S.fields i).core Q.ordinaryDomain Q.freeDomain,
      PreparedRecorded LaterWords (recut (S.fields 0).core Q.ordinaryDomain Q.freeDomain (inside 0))
        (Fin.snoc (fun i => recut (S.fields i).core Q.ordinaryDomain Q.freeDomain (inside i)) Q)

theorem CanAppend.reading {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop}
    (can : S.CanAppend v spec) : Nonempty (S.Reading v) := by
  obtain ⟨Q, done, inside, recorded⟩ := can
  obtain ⟨next, keep, slot, _, restrictions, last⟩ := S.exists_append done inside recorded
  have current (j : Fin (next.count + 1)) : (next.fields 0).core.realDomain ⊆ (next.fields j).core.realDomain :=
    (next.ready.2.2.2 j).symm.subset
  refine ⟨⟨next, ⟨keep, (current (keep 0)).trans (restrictions 0).domain_subset,
    fun i _ hx => (restrictions i).value _ (current (keep i) hx)⟩, slot, ?_⟩⟩
  intro x hx
  have there := current slot hx
  rw [last] at there ⊢
  exact done.field_value there

end PreparedState

/-- The local formation laws read only the slots selected by the finite
formula on its current prepared product.
Source: `04-calculus.tex:185–241,245–402,561–652`. -/
structure PreparedFormulaFormation (LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop)
    (Y : Fin (d + 1) → RealPacketField Tag F n b) (A : PacketRegimeWitness (Y 0).core) : Prop where
  ordinary : ∀ (S : PreparedState LaterWords Y A) (j : Fin n), S.CanAppend (value Y (.ordinary j))
    (RootExpression.ordinary (fun t => t j) (fun z => z j)
      ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt b))
  constant : ∀ (S : PreparedState LaterWords Y A) (c : ℝ), S.CanAppend (value Y (.const c))
    (RootExpression.joint (.constant c) (Fin.elim0 : Fin 0 → PacketCore Tag F n b))
  monomial : ∀ (S : PreparedState LaterWords Y A) (γ : Space m), S.CanAppend (value Y (.monomial γ))
    (Calculation.exponential (S.fields 0).core γ)
  sum : ∀ (S : PreparedState LaterWords Y A) (f g : PacketFormula (d + 1) n m k)
    (i j : Fin (S.count + 1)),
    EqOn (S.fields i).value (value Y f) (S.fields 0).core.realDomain →
    EqOn (S.fields j).value (value Y g) (S.fields 0).core.realDomain →
    S.CanAppend (value Y (.add f g))
      (Calculation.binary (S.fields 0).core (S.fields i).core (S.fields j).core (.add (.input 0) (.input 1)))
  product : ∀ (S : PreparedState LaterWords Y A) (f g : PacketFormula (d + 1) n m k)
    (i j : Fin (S.count + 1)),
    EqOn (S.fields i).value (value Y f) (S.fields 0).core.realDomain →
    EqOn (S.fields j).value (value Y g) (S.fields 0).core.realDomain →
    S.CanAppend (value Y (.mul f g))
      (Calculation.binary (S.fields 0).core (S.fields i).core (S.fields j).core (.mul (.input 0) (.input 1)))
  ordinaryDerivative : ∀ (S : PreparedState LaterWords Y A) (f : PacketFormula (d + 1) n m k)
    (i : Fin (S.count + 1)) (j : Fin n), Stage.wellFormed Y A f →
    EqOn (S.fields i).value (value Y f) (S.fields 0).core.realDomain →
    S.CanAppend (value Y (.deriv j f)) (Calculation.derivativeStep (S.fields i).core (Fin.castAdd k j))
  freeDerivative : ∀ (S : PreparedState LaterWords Y A) (f : PacketFormula (d + 1) n m k)
    (i : Fin (S.count + 1)) (j : Fin k), Stage.wellFormed Y A f →
    EqOn (S.fields i).value (value Y f) (S.fields 0).core.realDomain →
    S.CanAppend (value Y (.freeDeriv j f)) (Calculation.derivativeStep (S.fields i).core (Fin.natAdd n j))
  analytic : ∀ (S : PreparedState LaterWords Y A) (s : ℕ) (g : ComplexSpace s → ℂ) (U : Set (ComplexSpace s))
    (args : Fin s → PacketFormula (d + 1) n m k) (slots : Fin s → Fin (S.count + 1)),
    Stage.wellFormed Y A (.analytic s g U args) →
    (∀ i, EqOn (S.fields (slots i)).value (value Y (args i)) (S.fields 0).core.realDomain) →
    S.CanAppend (value Y (.analytic s g U args))
      (Calculation.analyticStep (S.fields 0).core (fun i => (S.fields (slots i)).core) g U)

private theorem collectPrepared {s : ℕ} (args : Fin s → PacketFormula (d + 1) n m k)
    (build : ∀ i (S : PreparedState LaterWords Y A), Nonempty (S.Reading (value Y (args i))))
    (S : PreparedState LaterWords Y A) :
    ∃ (T : PreparedState LaterWords Y A) (_ : S.Retains T) (slots : Fin s → Fin (T.count + 1)),
      ∀ i, EqOn (T.fields (slots i)).value (value Y (args i)) (T.fields 0).core.realDomain := by
  induction s generalizing S with
  | zero => exact ⟨S, PreparedState.Retains.refl S, Fin.elim0, fun i => i.elim0⟩
  | succ s ih =>
    obtain ⟨first⟩ := build 0 S
    obtain ⟨T, change, slots, reads⟩ :=
      ih (fun i => args i.succ) (fun i => build i.succ) first.next
    refine ⟨T, first.change.trans change, Fin.cons (change.index first.slot) slots, ?_⟩
    intro i
    induction i using Fin.cases with
    | zero => exact change.read first.slot first.value
    | succ i => exact reads i

/-- Read every operand in order on the prepared product it reaches. The
next operation reads all previous operands in its actual room.
Source: `04-calculus.tex:185–241,245–402,561–652`. -/
theorem PreparedFormulaFormation.evaluate (laws : PreparedFormulaFormation LaterWords Y A)
    (f : PacketFormula (d + 1) n m k) (valid : Stage.wellFormed Y A f) (S : PreparedState LaterWords Y A) :
    Nonempty (S.Reading (value Y f)) := by
  induction f generalizing S with
  | base i => exact ⟨⟨S, PreparedState.Retains.refl S, S.original i, S.value i⟩⟩
  | ordinary j => exact (laws.ordinary S j).reading
  | const c => exact (laws.constant S c).reading
  | monomial γ => exact (laws.monomial S γ).reading
  | add f g evalF evalG =>
    obtain ⟨left⟩ := evalF valid.1 S
    obtain ⟨right⟩ := evalG valid.2 left.next
    obtain ⟨out⟩ := (laws.sum right.next f g (right.change.index left.slot) right.slot
      (right.change.read left.slot left.value) right.value).reading
    exact ⟨out.after (left.change.trans right.change)⟩
  | mul f g evalF evalG =>
    obtain ⟨left⟩ := evalF valid.1 S
    obtain ⟨right⟩ := evalG valid.2 left.next
    obtain ⟨out⟩ := (laws.product right.next f g (right.change.index left.slot) right.slot
      (right.change.read left.slot left.value) right.value).reading
    exact ⟨out.after (left.change.trans right.change)⟩
  | deriv j f eval =>
    obtain ⟨arg⟩ := eval valid S
    obtain ⟨out⟩ := (laws.ordinaryDerivative arg.next f arg.slot j valid arg.value).reading
    exact ⟨out.after arg.change⟩
  | freeDeriv j f eval =>
    obtain ⟨arg⟩ := eval valid S
    obtain ⟨out⟩ := (laws.freeDerivative arg.next f arg.slot j valid arg.value).reading
    exact ⟨out.after arg.change⟩
  | analytic s g U args eval =>
    obtain ⟨T, change, slots, values⟩ := collectPrepared args (fun i => eval i (valid.2.2.2.1 i)) S
    obtain ⟨out⟩ := (laws.analytic T s g U args slots valid values).reading
    exact ⟨out.after change⟩

/-- A successful finite evaluation reads the original slots followed by
the selected formula results, all on the last prepared product.
Source: `04-calculus.tex:210–241,623–652,1068–1087`. -/
structure PreparedEvaluation (LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop)
    (Y : Fin (d + 1) → RealPacketField Tag F n b) (A : PacketRegimeWitness (Y 0).core)
    {s : ℕ} (formulas : Fin s → PacketFormula (d + 1) n m k) where
  state : PreparedState LaterWords Y A
  selected : Fin s → Fin (state.count + 1)
  values : ∀ i, EqOn (state.fields (selected i)).value (value Y (formulas i)) (state.fields 0).core.realDomain

namespace PreparedEvaluation

variable {s : ℕ} {formulas : Fin s → PacketFormula (d + 1) n m k}
  (evaluation : PreparedEvaluation LaterWords Y A formulas)

def slot : Fin (d + 1 + s) → Fin (evaluation.state.count + 1) :=
  Fin.append evaluation.state.original evaluation.selected

def fields (i : Fin (d + 1 + s)) : RealPacketField Tag F n b :=
  evaluation.state.fields (evaluation.slot i)

theorem slot_zero : evaluation.slot 0 = 0 := by
  rw [show (0 : Fin (d + 1 + s)) = Fin.castAdd s 0 from Fin.ext rfl, slot, Fin.append_left]
  exact evaluation.state.first

/-- The first evaluated field restricts the actual old frame. -/
theorem context : PacketRestriction (Y 0).core (evaluation.fields 0).core := by
  unfold fields
  rw [evaluation.slot_zero]
  exact evaluation.state.context

/-- A stored equation still has its original core on the common recut. -/
theorem stored_core (i : Fin (d + 1)) :
    ∃ h : Inside (Y i).core (evaluation.fields (Fin.castAdd s i)).core.ordinaryDomain
      (evaluation.fields (Fin.castAdd s i)).core.freeDomain,
      (evaluation.fields (Fin.castAdd s i)).core = recut (Y i).core _ _ h := by
  unfold fields slot
  rw [Fin.append_left]
  exact evaluation.state.original_core i

/-- The evaluated slot keeps its original index and its value throughout
the final product. -/
theorem result_value (i : Fin s) :
    EqOn (evaluation.fields (Fin.natAdd (d + 1) i)).value (value Y (formulas i))
      (evaluation.fields 0).core.realDomain := by
  unfold fields
  rw [evaluation.slot_zero]
  unfold slot
  rw [Fin.append_right]
  exact evaluation.values i

/-- The numerical square may read the entire evaluated list, including
repeated slots, from the exact selected prepared record. -/
theorem ready :
    PreparedRecorded LaterWords (evaluation.fields 0).core (fun i => (evaluation.fields i).core) ∧
      (evaluation.fields 0).Positive ∧
      Compatible (evaluation.fields 0).core (fun i => (evaluation.fields i).core) ∧
      ∀ i, (evaluation.fields i).core.realDomain = (evaluation.fields 0).core.realDomain := by
  have head : evaluation.fields 0 = evaluation.state.fields 0 := by rw [fields, evaluation.slot_zero]
  have ready := evaluation.state.ready
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [head]
    exact ready.1.select evaluation.slot
  · rw [head]
    exact ready.2.1
  · rw [head]
    exact fun i => ready.2.2.1 (evaluation.slot i)
  · intro i
    rw [head]
    exact ready.2.2.2 (evaluation.slot i)

end PreparedEvaluation

/-- Evaluate the actual formulas in order, preserving the original
equations and every result on the final common product.
Source: `04-calculus.tex:210–241,1068–1087`. -/
theorem PreparedFormulaFormation.evaluateList (laws : PreparedFormulaFormation LaterWords Y A)
    (ready : PreparedRawReady LaterWords Y) {s : ℕ} (formulas : Fin s → PacketFormula (d + 1) n m k)
    (valid : ∀ i, Stage.wellFormed Y A (formulas i)) : Nonempty (PreparedEvaluation LaterWords Y A formulas) := by
  obtain ⟨state, _, slots, values⟩ := collectPrepared formulas
    (fun i => laws.evaluate (formulas i) (valid i)) (PreparedState.initial ready)
  exact ⟨⟨state, slots, values⟩⟩

#print axioms PreparedState.CanAppend.reading
#print axioms PreparedFormulaFormation.evaluate
#print axioms PreparedEvaluation.context
#print axioms PreparedEvaluation.stored_core
#print axioms PreparedEvaluation.result_value
#print axioms PreparedEvaluation.ready
#print axioms PreparedFormulaFormation.evaluateList

end Hilbert16.CleanRoom.PacketFormula
