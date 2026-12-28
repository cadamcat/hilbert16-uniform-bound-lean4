import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.RecordedCalculation
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawFormationState
import Hilbert16.EliminationCharts.ImplicitGraphScales
/-! # Formation on the retained product of the current formula -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open JointGrowth

open private follow operation from Hilbert16.CleanRoom.PacketFormula

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

abbrev Prefix (Y : Fin (d + 1) → RealPacketField Tag F n b) (B : PacketRegimeWitness (Y 0).core) :=
  (CurrentState.initial Y B).Change

/-- The nonpolynomial constructors that require a continuation of their own raw outputs.
Each continuation returns the appended list on its selected room.
Source: `04-calculus.tex:185–241,356–402,561–652`. -/
structure OtherFormation (Y : Fin (d + 1) → RealPacketField Tag F n b)
    (B : PacketRegimeWitness (Y 0).core) : Prop where
  ordinary : ∀ (P : Prefix Y B), Recorded (P.next.cores 0) P.next.cores → P.next.SameRoom →
    ∀ j : Fin n, ∃ Q, Calculation.Done P.next.cores P.next.regime (value Y (.ordinary j))
      (RootExpression.ordinary (fun t => t j) (fun z => z j)
        ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt b)) Q
  derivative : ∀ (P : Prefix Y B), Recorded (P.next.cores 0) P.next.cores → P.next.SameRoom →
    ∀ (f : PacketFormula (d + 1) n m k), Stage.wellFormed Y B f →
    ∀ (i : Fin (P.next.count + 1)),
    EqOn (P.next.field i).value (value Y f) (P.next.cores i).realDomain →
    (∀ j : Fin n, ∃ Q, Calculation.Done P.next.cores P.next.regime (value Y (.deriv j f))
      (Calculation.derivativeStep (P.next.cores i) (Fin.castAdd k j)) Q) ∧
    (∀ j : Fin k, ∃ Q, Calculation.Done P.next.cores P.next.regime (value Y (.freeDeriv j f))
      (Calculation.derivativeStep (P.next.cores i) (Fin.natAdd n j)) Q)
  analytic : ∀ (P : Prefix Y B), Recorded (P.next.cores 0) P.next.cores → P.next.SameRoom →
    ∀ (s : ℕ) (g : ComplexSpace s → ℂ) (U : Set (ComplexSpace s))
    (args : Fin s → PacketFormula (d + 1) n m k), Stage.wellFormed Y B (.analytic s g U args) →
    ∀ (atSlot : Fin s → Fin (P.next.count + 1)),
    (∀ i, EqOn (P.next.field (atSlot i)).value (value Y (args i)) (P.next.cores (atSlot i)).realDomain) →
    ∃ Q, Calculation.Done P.next.cores P.next.regime (value Y (.analytic s g U args))
      (Calculation.analyticStep (P.next.cores 0) (fun i => P.next.cores (atSlot i)) g U) Q

private theorem operation_exists {S : CurrentState Tag F b d} {v : Space (n + k) → ℝ}
    {spec : PacketCore Tag F n b → Prop} (existsDone : ∃ K, Calculation.Done S.cores S.regime v spec K) :
    ∃ out, operation S v spec = some out := by
  rw [operation, dite_eq_left existsDone]
  exact ⟨_, rfl⟩

private theorem collect_exists {s : ℕ} (args : Fin s → PacketFormula (d + 1) n m k)
    (build : ∀ i (P : Prefix Y B), P.next.SameRoom →
      ∃ out, interpretOn Y (args i) P.next = some out)
    (P : Prefix Y B) (room : P.next.SameRoom) :
    ∃ out : Arguments P.next s, collectCurrent s (fun i => interpretOn Y (args i)) P.next = some out ∧
      out.change.next.SameRoom ∧
      ∀ i, EqOn (out.change.next.field (out.selected i)).value (value Y (args i))
        (out.change.next.cores (out.selected i)).realDomain := by
  induction s generalizing P with
  | zero => exact ⟨_, rfl, room, fun i => i.elim0⟩
  | succ s ih =>
    obtain ⟨head, hHead⟩ := build 0 P room
    let later := CurrentState.Change.thenChange _ P head.change
    obtain ⟨tail, hTail, tailRoom, reads⟩ := ih (fun i => args i.succ)
      (fun i => build i.succ) later (interpretOn_sameRoom room hHead)
    let result : Arguments P.next (s + 1) := .cons head tail
    refine ⟨result, ?_, tailRoom, ?_⟩
    · rw [collectCurrent]
      exact Option.bind_eq_some_iff.mpr ⟨head, hHead, Option.bind_eq_some_iff.mpr ⟨tail, hTail, rfl⟩⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact tail.change.retained_value head.slot (interpretOn_value P hHead)
      | succ i => exact reads i

private theorem monomial_exists (joint : ListedJoint) (P : Prefix Y B)
    (listed : Recorded (P.next.cores 0) P.next.cores) (γ : Space m) :
    ∃ Q, Calculation.Done P.next.cores P.next.regime (value Y (.monomial γ))
      (Calculation.exponential (P.next.cores 0) γ) Q := by
  let C := P.next.cores 0
  let Z := Calculation.currentCore C γ
  have inside (i) : Inside (P.next.cores i) Z.ordinaryDomain Z.freeDomain :=
    ⟨C.ordinaryDomain_open, C.ordinary_contains, C.freeDomain_open, fun x hx =>
      listed.domain i ((C.real_domain_product x).mpr hx)⟩
  let A := P.next.regime
  let regime : PacketRegimeWitness (recut C Z.ordinaryDomain Z.freeDomain (inside 0)) :=
    ⟨A.point, fun i => (C.real_domain_product _).mp (A.admissible i), A.ordinary_converges,
      A.flag, A.flag_saturated, A.flag_scale, A.flag_background⟩
  have result := Calculation.monomial_recorded (X := P.next.cores) (A := A) joint (P.next.field 0) rfl γ listed inside
    regime
  obtain ⟨cut, ⟨inside', record⟩, current, _, spec⟩ := result
  refine ⟨Z, Calculation.done_of_core _ _ _ _ cut inside' record ?_ spec⟩
  intro x hx
  have currentRoom : x ∈ C.realDomain := hx
  have oldRoom : x ∈ (Y 0).core.realDomain := P.context.real_subset currentRoom
  have band : C.firstBand = (Y 0).core.firstBand := Fin.ext (C.firstBand_zero.trans (Y 0).core.firstBand_zero.symm)
  have scale : (P.next.field 0).scale x = (Y 0).scale x := by
    funext j
    have inCurrent : x ∈ (P.next.field 0).core.realDomain := currentRoom
    simp only [RealPacketField.scale, dite_eq_left inCurrent, dite_eq_left oldRoom]
    exact (C.realScale_identity x currentRoom j).symm.trans
      ((congrFun (realScaleFunction_eq_of_shared_logarithms (Y 0).core C
        P.context.logarithm band P.context.lift oldRoom currentRoom) j).trans
          ((Y 0).core.realScale_identity x oldRoom j))
  simpa only [value, eval, scale] using current x hx

private theorem binary_exists (joint : ListedJoint) {S : CurrentState Tag F b d}
    (listed : Recorded (S.cores 0) S.cores) (room : S.SameRoom) (i j : Fin (S.count + 1))
    (p : PacketPolynomial 2) (v : Space (n + k) → ℝ)
    (actual : ∀ x ∈ (S.cores 0).realDomain,
      p.eval (fun e => (S.cores (![i,j] e)).realFunction x) = (v x : ℂ)) :
    ∃ out, operation S v (Calculation.binary (S.cores 0) (S.cores i) (S.cores j) p) = some out := by
  obtain ⟨Q, done⟩ := Calculation.polynomial_recorded (A := S.regime) joint listed ![i,j] p v actual
  have operands : S.cores ∘ ![i,j] = ![S.cores i,S.cores j] := by
    funext e
    fin_cases e <;> rfl
  have compat := S.compatible listed room
  rw [operands] at done
  exact operation_exists ⟨Q, ⟨done.1, done.2.1, done.2.2.1, done.2.2.2.1, compat i, compat j, done.2.2.2.2⟩⟩

private theorem real_function_of_field {S : CurrentState Tag F b d} (i : Fin (S.count + 1))
    {x : Space (n + k)} (inside : x ∈ (S.cores i).realDomain) :
    (S.cores i).realFunction x = ((S.field i).value x : ℂ) :=
  ((S.cores i).realFunction_identity x inside).symm.trans ((S.field i).actual x inside)

/-- Each constructor runs on the state left by its immediate predecessors.
The two arithmetic constructors and the constant use the same polynomial law.
Source: `04-calculus.tex:185–241,245–402,561–652`. -/
theorem formationOn (joint : ListedJoint) (other : OtherFormation Y B)
    (old : Recorded (Y 0).core (fun i => (Y i).core)) (f : PacketFormula (d + 1) n m k)
    (wf : Stage.wellFormed Y B f) :
    ∀ (P : Prefix Y B), P.next.SameRoom → ∃ out, interpretOn Y f P.next = some out := by
  induction f with
  | base i => exact fun P _ => ⟨P.next.lookup i, rfl⟩
  | ordinary j =>
    intro P room
    exact operation_exists (other.ordinary P (P.listed old) room j)
  | const r =>
    intro P room
    let noInput : Fin 0 → Fin (P.next.count + 1) := Fin.elim0
    have noCores : P.next.cores ∘ noInput = (Fin.elim0 : Fin 0 → PacketCore Tag F n b) :=
      funext fun i => i.elim0
    have done := Calculation.polynomial_recorded (A := P.next.regime) joint (P.listed old) noInput (.constant r)
      (value Y (.const r)) (fun _ _ => rfl)
    rw [noCores] at done
    exact operation_exists done
  | monomial γ =>
    intro P _
    exact operation_exists (monomial_exists joint P (P.listed old) γ)
  | add f g buildF buildG =>
    intro P room
    have valid : Stage.wellFormed Y B f ∧ Stage.wellFormed Y B g := wf
    obtain ⟨left, hLeft⟩ := buildF valid.1 P room
    let first := CurrentState.Change.thenChange _ P left.change
    have firstRoom := interpretOn_sameRoom room hLeft
    obtain ⟨right, hRight⟩ := buildG valid.2 first firstRoom
    let second := CurrentState.Change.thenChange _ first right.change
    let i := right.change.keep left.slot
    let j := right.slot
    have secondRoom := interpretOn_sameRoom firstRoom hRight
    have l := right.change.retained_value left.slot (interpretOn_value P hLeft)
    have r : EqOn (right.change.next.field j).value (value Y g) (right.change.next.cores j).realDomain :=
      interpretOn_value first hRight
    obtain ⟨Q, hQ⟩ := binary_exists joint (second.listed old) secondRoom i j
      (.add (.input 0) (.input 1)) (value Y (.add f g)) (by
        intro x hx
        have hi := (secondRoom i).symm.subset hx
        have hj := (secondRoom j).symm.subset hx
        change (right.change.next.cores i).realFunction x + (right.change.next.cores j).realFunction x = _
        rw [real_function_of_field i hi, real_function_of_field j hj, l hi, r hj]
        exact (Complex.ofReal_add _ _).symm)
    refine ⟨follow (follow left right) Q, ?_⟩
    rw [interpretOn]
    exact Option.bind_eq_some_iff.mpr ⟨left, hLeft, Option.bind_eq_some_iff.mpr ⟨right, hRight,
      Option.bind_eq_some_iff.mpr ⟨Q, hQ, rfl⟩⟩⟩
  | mul f g buildF buildG =>
    intro P room
    have valid : Stage.wellFormed Y B f ∧ Stage.wellFormed Y B g := wf
    obtain ⟨left, hLeft⟩ := buildF valid.1 P room
    let first := CurrentState.Change.thenChange _ P left.change
    have firstRoom := interpretOn_sameRoom room hLeft
    obtain ⟨right, hRight⟩ := buildG valid.2 first firstRoom
    let second := CurrentState.Change.thenChange _ first right.change
    let i := right.change.keep left.slot
    let j := right.slot
    have secondRoom := interpretOn_sameRoom firstRoom hRight
    have l := right.change.retained_value left.slot (interpretOn_value P hLeft)
    have r : EqOn (right.change.next.field j).value (value Y g) (right.change.next.cores j).realDomain :=
      interpretOn_value first hRight
    obtain ⟨Q, hQ⟩ := binary_exists joint (second.listed old) secondRoom i j
      (.mul (.input 0) (.input 1)) (value Y (.mul f g)) (by
        intro x hx
        have hi := (secondRoom i).symm.subset hx
        have hj := (secondRoom j).symm.subset hx
        change (right.change.next.cores i).realFunction x * (right.change.next.cores j).realFunction x = _
        rw [real_function_of_field i hi, real_function_of_field j hj, l hi, r hj]
        exact (Complex.ofReal_mul _ _).symm)
    refine ⟨follow (follow left right) Q, ?_⟩
    rw [interpretOn]
    exact Option.bind_eq_some_iff.mpr ⟨left, hLeft, Option.bind_eq_some_iff.mpr ⟨right, hRight,
      Option.bind_eq_some_iff.mpr ⟨Q, hQ, rfl⟩⟩⟩
  | deriv j f build =>
    intro P room
    have valid : Stage.wellFormed Y B f := wf
    obtain ⟨arg, hArg⟩ := build valid P room
    let current := CurrentState.Change.thenChange _ P arg.change
    have room' := interpretOn_sameRoom room hArg
    have law := other.derivative current (current.listed old) room' f valid arg.slot
      (interpretOn_value P hArg)
    obtain ⟨Q, hQ⟩ := operation_exists (law.1 j)
    refine ⟨follow arg Q, ?_⟩
    rw [interpretOn]
    exact Option.bind_eq_some_iff.mpr ⟨arg, hArg, Option.bind_eq_some_iff.mpr ⟨Q, hQ, rfl⟩⟩
  | freeDeriv j f build =>
    intro P room
    have valid : Stage.wellFormed Y B f := wf
    obtain ⟨arg, hArg⟩ := build valid P room
    let current := CurrentState.Change.thenChange _ P arg.change
    have room' := interpretOn_sameRoom room hArg
    have law := other.derivative current (current.listed old) room' f valid arg.slot
      (interpretOn_value P hArg)
    obtain ⟨Q, hQ⟩ := operation_exists (law.2 j)
    refine ⟨follow arg Q, ?_⟩
    rw [interpretOn]
    exact Option.bind_eq_some_iff.mpr ⟨arg, hArg, Option.bind_eq_some_iff.mpr ⟨Q, hQ, rfl⟩⟩
  | analytic s g U args build =>
    intro P room
    have valid (i) : Stage.wellFormed Y B (args i) := wf.2.2.2.1 i
    obtain ⟨collected, computed, sameRoom, values⟩ :=
      collect_exists args (fun i => build i (valid i)) P room
    let current := CurrentState.Change.thenChange _ P collected.change
    obtain ⟨Q, hQ⟩ := operation_exists (other.analytic current (current.listed old) sameRoom s g U
      args wf collected.selected values)
    refine ⟨.after collected.change Q, ?_⟩
    rw [interpretOn]
    exact Option.bind_eq_some_iff.mpr ⟨collected, computed, Option.bind_eq_some_iff.mpr ⟨Q, hQ, rfl⟩⟩

/-- Run formula formation at the original slots. -/
theorem formation (joint : ListedJoint) (other : OtherFormation Y B)
    (ready : Stage.RawReady Y) (f : PacketFormula (d + 1) n m k) (wf : Stage.wellFormed Y B f) :
    (interpret Y B f).isSome := by
  obtain ⟨out, computed⟩ := formationOn joint other ready.1 f wf
    (CurrentState.Change.same (CurrentState.initial Y B)) ready.2.2.2
  change interpretOn Y f (CurrentState.initial Y B) = some out at computed
  unfold interpret
  rw [computed]
  rfl

#print axioms formationOn
#print axioms formation

end Hilbert16.CleanRoom.PacketFormula
