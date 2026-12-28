import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Evaluation of a finite formula from the slots of its stage -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {Tag : Type} {m n k s d : ℕ} {F : FlagSignature m k} {b : Space n}

namespace Calculation

/-- Only use the analytic map at admitted arguments. The real room
of the result may be a proper tail of every input room.
Source: `04-calculus.tex:197–209,223–241,623–652`. -/
def analyticStep (C : PacketCore Tag F n b) (Y : Fin s → PacketCore Tag F n b)
    (G : ComplexSpace s → ℂ) (U : Set (ComplexSpace s)) (K : PacketCore Tag F n b) : Prop :=
  Compatible C Y ∧ IsOpen U ∧ AnalyticOnNhd ℂ G U ∧
  (∀ t ∈ U, (∀ i, (t i).im = 0) → (G t).im = 0) ∧
  (∀ i, (Y i).tree.array.IsPositive ∧ K.realDomain ⊆ (Y i).realDomain) ∧
  (fun i => ((Y i).coefficient true 0).value (fun j => (b j : ℂ))) ∈ U ∧
  (∀ x ∈ K.realDomain, (fun i => (Y i).realFunction x) ∈ U ∧
    K.realFunction x = G (fun i => (Y i).realFunction x)) ∧
  (∀ r x, x ∈ K.central.domain r →
    ∃ (W : Set (ComplexSpace (n + k))) (rep : ∀ i, (Y i).central.Representative),
      IsOpen W ∧ x ∈ W ∧ W ⊆ K.central.domain r ∧
      (∀ i, (Y i).central.tag (rep i) = K.central.tag r ∧ W ⊆ (Y i).central.domain (rep i)) ∧
      ∀ y ∈ W, (fun i => (Y i).central.value (rep i) y) ∈ U ∧
        K.central.value r y = G (fun i => (Y i).central.value (rep i) y)) ∧
  (∀ sign (j : Fin m) r x, x ∈ (K.raw sign ⟨j.castSucc, 0⟩).domain r →
    ∃ (W : Set (ComplexSpace (n + k)))
      (rep : ∀ i, ((Y i).raw sign ⟨j.castSucc, 0⟩).Representative),
      IsOpen W ∧ x ∈ W ∧ W ⊆ (K.raw sign ⟨j.castSucc, 0⟩).domain r ∧
      (∀ i, ((Y i).raw sign ⟨j.castSucc, 0⟩).tag (rep i) =
        (K.raw sign ⟨j.castSucc, 0⟩).tag r ∧
        W ⊆ ((Y i).raw sign ⟨j.castSucc, 0⟩).domain (rep i)) ∧
      ∀ y ∈ W, (fun i => ((Y i).raw sign ⟨j.castSucc, 0⟩).value (rep i) y) ∈ U ∧
        (K.raw sign ⟨j.castSucc, 0⟩).value r y =
          G (fun i => ((Y i).raw sign ⟨j.castSucc, 0⟩).value (rep i) y)) ∧
  K.tree.array.IsPositive ∧
  ∀ sign ν, ((K.tree.array sign).coeff ν : Germ (𝓝 b) ℂ) = coefficient Y G sign ν

end Calculation

namespace PacketFormula

open Classical in
def collect {α : Type*} (terms : Fin s → Option α) : Option (Fin s → α) :=
  if h : ∀ i, (terms i).isSome then some (fun i => (terms i).get (h i)) else none

variable (Y : Fin (d + 1) → RealPacketField Tag F n b) (A : PacketRegimeWitness (Y 0).core)

def value (f : PacketFormula (d + 1) n m k) : Space (n + k) → ℝ :=
  f.eval (fun i => (Y i).value) (Y 0).scale

/-- Carry the visible result through the next expression while keeping the whole state. -/
private def follow {S : CurrentState Tag F b d} (first : S.Execution)
    (second : first.change.next.Execution) : S.Execution :=
  .after first.change second

/-- The collected argument slots in the room left by the last argument. -/
inductive Arguments : CurrentState Tag F b d → ℕ → Type 1
  | nil (S : CurrentState Tag F b d) : Arguments S 0
  | cons {S : CurrentState Tag F b d} {r : ℕ} (head : S.Execution)
      (tail : Arguments head.change.next r) : Arguments S (r + 1)

namespace Arguments

def change : {S : CurrentState Tag F b d} → {r : ℕ} → Arguments S r → S.Change
  | S, _, .nil _ => CurrentState.Change.same S
  | S, _, .cons head tail => CurrentState.Change.thenChange S head.change tail.change

def selected : {S : CurrentState Tag F b d} → {r : ℕ} → (Z : Arguments S r) →
    Fin r → Fin (Z.change.next.count + 1)
  | _, _, .nil _ => Fin.elim0
  | _, _, .cons head tail => Fin.cons (tail.change.keep head.slot) tail.selected

end Arguments

/-- Evaluate the arguments in their order, bringing the earlier results to the latest room. -/
def collectCurrent : ∀ r : ℕ, (Fin r → (S : CurrentState Tag F b d) → Option S.Execution) →
    (S : CurrentState Tag F b d) → Option (Arguments S r)
  | 0, _, S => some (.nil S)
  | r + 1, term, S => do
    let head ← term 0 S
    let tail ← collectCurrent r (fun i => term i.succ) head.change.next
    pure (.cons head tail)

open Classical in
private def operation (S : CurrentState Tag F b d) (v : Space (n + k) → ℝ)
    (spec : PacketCore Tag F n b → Prop) : Option S.Execution :=
  if ready : ∃ K, Calculation.Done S.cores S.regime v spec K then
    some (S.append ready.choose ready.choose_spec)
  else none

/-- Reading a successful operation from the retained product gives the field chosen by the calculation. -/
theorem operation_result (S : CurrentState Tag F b d) (v : Space (n + k) → ℝ)
    (spec : PacketCore Tag F n b → Prop) :
    (operation S v spec).map (CurrentState.Execution.result S) = Calculation.run S.cores S.regime v spec := by
  by_cases ready : ∃ K, Calculation.Done S.cores S.regime v spec K
  · rw [operation, Calculation.run, dite_eq_left ready, dite_eq_left ready]
    exact congrArg some (CurrentState.append_result _ _ _)
  · rw [operation, Calculation.run, dite_eq_right ready, dite_eq_right ready]
    rfl

/-- Interpret the nodes from the leaves upwards on the retained product of the preceding
calculation. A later operand reads every earlier result on the current room.
Source: `04-calculus.tex:185–241,245–402,623–652`; `05-elimination.tex:264–281`. -/
def interpretOn : PacketFormula (d + 1) n m k → (S : CurrentState Tag F b d) → Option S.Execution
  | .base i, S => some (S.lookup i)
  | .ordinary j, S => operation S (value Y (.ordinary j))
      (RootExpression.ordinary (fun t => t j) (fun z => z j)
        ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt b))
  | .const c, S => operation S (value Y (.const c))
      (RootExpression.joint (.constant c) (Fin.elim0 : Fin 0 → PacketCore Tag F n b))
  | .monomial γ, S => operation S (value Y (.monomial γ)) (Calculation.exponential (S.cores 0) γ)
  | .add f g, S => do
      let X ← interpretOn f S
      let Z ← interpretOn g X.change.next
      let T := Z.change.next
      let Q ← operation T (value Y (.add f g))
        (Calculation.binary (T.cores 0) (T.cores (Z.change.keep X.slot)) (T.cores Z.slot)
          (.add (.input 0) (.input 1)))
      pure (follow (follow X Z) Q)
  | .mul f g, S => do
      let X ← interpretOn f S
      let Z ← interpretOn g X.change.next
      let T := Z.change.next
      let Q ← operation T (value Y (.mul f g))
        (Calculation.binary (T.cores 0) (T.cores (Z.change.keep X.slot)) (T.cores Z.slot)
          (.mul (.input 0) (.input 1)))
      pure (follow (follow X Z) Q)
  | .deriv j f, S => do
      let X ← interpretOn f S
      let Q ← operation X.change.next (value Y (.deriv j f))
        (Calculation.derivativeStep (X.change.next.cores X.slot) (Fin.castAdd k j))
      pure (follow X Q)
  | .freeDeriv j f, S => do
      let X ← interpretOn f S
      let Q ← operation X.change.next (value Y (.freeDeriv j f))
        (Calculation.derivativeStep (X.change.next.cores X.slot) (Fin.natAdd n j))
      pure (follow X Q)
  | .analytic s G U fs, S => do
      let Z ← collectCurrent s (fun i => interpretOn (fs i)) S
      let T := Z.change.next
      let Q ← operation T (value Y (.analytic s G U fs))
        (Calculation.analyticStep (T.cores 0) (fun i => T.cores (Z.selected i)) G U)
      pure (.after Z.change Q)

def interpret (f : PacketFormula (d + 1) n m k) : Option (RealPacketField Tag F n b) :=
  (interpretOn Y f (CurrentState.initial Y A)).map (CurrentState.Execution.result (CurrentState.initial Y A))

private theorem operation_done {S : CurrentState Tag F b d}
    {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop}
    {out : S.Execution} (h : operation S v spec = some out) :
    ∃ (Q : PacketCore Tag F n b) (done : Calculation.Done S.cores S.regime v spec Q),
      out = S.append Q done ∧ EqOn done.field.value v Q.realDomain := by
  unfold operation at h
  split at h
  · rename_i ready
    exact ⟨ready.choose, ready.choose_spec, (Option.some.inj h).symm, ready.choose_spec.field_value⟩
  · contradiction

/-- The selected last operation, including the state received by that operation. -/
def Completed (S : CurrentState Tag F b d) (f : PacketFormula (d + 1) n m k)
    (out : S.Execution) : Prop :=
  ∃ (before : S.Change) (spec : PacketCore Tag F n b → Prop) (Q : PacketCore Tag F n b)
    (done : Calculation.Done before.next.cores before.next.regime (value Y f) spec Q),
    out.change.next = (before.next.append Q done).change.next ∧
      out.result S = done.field ∧ EqOn done.field.value (value Y f) Q.realDomain

private theorem parent_completed {S : CurrentState Tag F b d} {f : PacketFormula (d + 1) n m k}
    (before : S.Change) {spec : PacketCore Tag F n b → Prop}
    {last : before.next.Execution} {out : S.Execution}
    (h : operation before.next (value Y f) spec = some last)
    (next : out.change.next = last.change.next) (read : out.result S = last.result before.next) :
    Completed Y S f out := by
  obtain ⟨Q, done, rfl, actual⟩ := operation_done h
  exact ⟨before, spec, Q, done, next, read.trans (CurrentState.append_result _ _ _), actual⟩

/-- Read the last operation of a calculation that performs at least one operation. -/
theorem interpretOn_completed (f : PacketFormula (d + 1) n m k)
    (isOperation : ∀ i, f ≠ .base i) {S : CurrentState Tag F b d} {out : S.Execution}
    (h : interpretOn Y f S = some out) : Completed Y S f out := by
  cases f with
  | base i => exact (isOperation i rfl).elim
  | ordinary _ | const _ | monomial _ =>
    exact parent_completed Y (CurrentState.Change.same S) h rfl rfl
  | add _ _ | mul _ _ =>
    rw [interpretOn] at h
    obtain ⟨left, _, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨right, _, finish⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨Q, done, selected⟩ := Option.bind_eq_some_iff.mp finish
    cases Option.some.inj selected
    exact parent_completed Y (CurrentState.Change.thenChange S left.change right.change) done rfl rfl
  | deriv _ _ | freeDeriv _ _ =>
    rw [interpretOn] at h
    obtain ⟨arg, _, finish⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Q, done, selected⟩ := Option.bind_eq_some_iff.mp finish
    cases Option.some.inj selected
    exact parent_completed Y arg.change done rfl rfl
  | analytic _ _ _ _ =>
    rw [interpretOn] at h
    obtain ⟨args, _, finish⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Q, done, selected⟩ := Option.bind_eq_some_iff.mp finish
    cases Option.some.inj selected
    exact parent_completed Y args.change done rfl rfl

/-- The result of any calculation, including a stored operand, restricts the contextual packet. -/
theorem interpret_restriction (compat : Compatible (Y 0).core (fun i => (Y i).core))
    (f : PacketFormula (d + 1) n m k) {Q : RealPacketField Tag F n b}
    (ok : interpret Y A f = some Q) : PacketRestriction (Y 0).core Q.core := by
  classical
  by_cases base : ∃ i, f = .base i
  · obtain ⟨i, rfl⟩ := base
    change some (Y i) = some Q at ok
    cases Option.some.inj ok
    exact compat i
  · obtain ⟨out, computed, rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨before, _, Q, done, _, read, _⟩ :=
      interpretOn_completed Y f (fun i hi => base ⟨i, hi⟩) computed
    rw [read]
    exact Hilbert16.EliminationCharts.packetRestriction_comp before.context done.1

#print axioms interpretOn_completed
#print axioms operation_result
#print axioms interpret_restriction

#print axioms interpret

end PacketFormula

end Hilbert16.CleanRoom
