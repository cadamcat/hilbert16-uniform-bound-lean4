import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
/-! # The common room and actual values during formula formation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open JointGrowth

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

namespace CurrentState

variable {S : CurrentState Tag F b d}

def SameRoom (S : CurrentState Tag F b d) : Prop :=
  ∀ i, (S.cores i).realDomain = (S.cores 0).realDomain

/-- An old slot keeps its actual value on its smaller domain. -/
theorem Change.subset (change : S.Change) (i : Fin (S.count + 1)) :
    (change.next.cores (change.keep i)).realDomain ⊆ (S.cores i).realDomain := by
  let C := change.next.cores (change.keep i)
  have inside : Inside C C.ordinaryDomain C.freeDomain :=
    ⟨C.ordinaryDomain_open, C.ordinary_contains, C.freeDomain_open, fun x h => (C.real_domain_product x).mpr h⟩
  obtain ⟨old, _⟩ := change.retained i inside
  exact fun x hx => old.2.2.2 ((C.real_domain_product x).mp hx)

/-- On one common product, the members of the selected list restrict the current context. -/
theorem compatible (old : Recorded (S.cores 0) S.cores) (domains : S.SameRoom) :
    Compatible (S.cores 0) S.cores := by
  obtain ⟨_, T, index, eq, _, _⟩ := old
  intro i
  let atom := T (index i)
  have same : atom.core = S.cores i := eq i
  refine ⟨?_, ?_, ?_, ?_, (domains i).subset,
    fun R => ⟨R, R.refines_refl, fun Q => Eventually.of_forall fun a => (domains i).symm.subset (Q.point_admissible a)⟩⟩
  · exact (congrArg (fun K : PacketCore Tag F n b => K.backgroundAtlas) same).symm.trans
      atom.backgroundAtlas_frame
  · exact (congrArg (fun K : PacketCore Tag F n b => K.background) same).symm.trans atom.background_frame
  · exact (congrArg (fun K : PacketCore Tag F n b => K.logarithm) same).symm.trans atom.logarithm_frame
  · exact (congrArg (fun K : PacketCore Tag F n b => K.realLift) same).symm.trans atom.realLift_frame

/-- The selected append gives every field the actual output product. -/
theorem append_sameRoom {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop}
    (Q : PacketCore Tag F n b) (done : Calculation.Done S.cores S.regime v spec Q) :
    (S.append Q done).change.next.SameRoom := by
  intro i
  have atI := append_domains S Q done i
  have atZero := append_domains S Q done 0
  ext x
  rw [((S.append Q done).change.next.cores i).real_domain_product,
    ((S.append Q done).change.next.cores 0).real_domain_product, atI.1, atI.2, atZero.1, atZero.2]

end CurrentState

/-- The current fields still share a room, whether the expression reads a slot or appends a result. -/
theorem interpretOn_sameRoom {S : CurrentState Tag F b d} (room : S.SameRoom)
    {f : PacketFormula (d + 1) n m k} {out : S.Execution}
    (h : interpretOn Y f S = some out) : out.change.next.SameRoom := by
  classical
  by_cases base : ∃ i, f = .base i
  · obtain ⟨i, rfl⟩ := base
    change some (S.lookup i) = some out at h
    cases Option.some.inj h
    exact room
  · obtain ⟨before, _, Q, done, same, _, _⟩ :=
      interpretOn_completed Y f (fun i hi => base ⟨i, hi⟩) h
    rw [same]
    exact CurrentState.append_sameRoom Q done

/-- The input field for a formula lookup is read through the current index map. -/
theorem interpretOn_value {f : PacketFormula (d + 1) n m k}
    (past : (CurrentState.initial Y B).Change) {out : past.next.Execution}
    (ok : interpretOn Y f past.next = some out) :
    EqOn (out.result past.next).value (value Y f) (out.result past.next).core.realDomain := by
  classical
  by_cases base : ∃ i, f = .base i
  · obtain ⟨i, rfl⟩ := base
    change some (past.next.lookup i) = some out at ok
    cases Option.some.inj ok
    change EqOn (past.next.field (past.next.original i)).value (Y i).value _
    have index : past.next.original i = past.keep i := congrFun past.original i
    rw [index]
    exact fun x _ => congrFun (past.value i) x
  · obtain ⟨_, _, Q, _, _, same, actual⟩ :=
      interpretOn_completed Y f (fun i hi => base ⟨i, hi⟩) ok
    rwa [same]

/-- Carry an identity on an argument through the calculation of later arguments. -/
theorem CurrentState.Change.retained_value {S : CurrentState Tag F b d} (change : S.Change)
    (i : Fin (S.count + 1)) {v : Space (n + k) → ℝ}
    (actual : EqOn (S.field i).value v (S.cores i).realDomain) :
    EqOn (change.next.field (change.keep i)).value v (change.next.cores (change.keep i)).realDomain :=
  fun x hx => (congrFun (change.value i) x).trans (actual (change.subset i hx))

open private operation_done from Hilbert16.CleanRoom.PacketFormula

/-- Every selected argument has its formula value on the room reached by the collection. -/
theorem collectCurrent_values {s : ℕ} (args : Fin s → PacketFormula (d + 1) n m k)
    (past : (CurrentState.initial Y B).Change) {Z : Arguments past.next s}
    (ok : collectCurrent s (fun i => interpretOn Y (args i)) past.next = some Z) :
    ∀ i, EqOn (Z.change.next.field (Z.selected i)).value (value Y (args i))
      (Z.change.next.cores (Z.selected i)).realDomain := by
  induction s generalizing past with
  | zero => intro i; exact i.elim0
  | succ s ih =>
    rw [collectCurrent] at ok
    obtain ⟨head, hHead, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, hTail, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    intro i
    induction i using Fin.cases with
    | zero => exact tail.change.retained_value head.slot (interpretOn_value past hHead)
    | succ i =>
      exact ih (fun i => args i.succ) (CurrentState.Change.thenChange _ past head.change) hTail i

/-- Collecting successful arguments keeps one common room in the resulting state. -/
theorem collectCurrent_sameRoom {s : ℕ} (args : Fin s → PacketFormula (d + 1) n m k)
    {S : CurrentState Tag F b d} (room : S.SameRoom) {Z : Arguments S s}
    (ok : collectCurrent s (fun i => interpretOn Y (args i)) S = some Z) : Z.change.next.SameRoom := by
  induction s generalizing S with
  | zero =>
    rw [collectCurrent] at ok
    cases Option.some.inj ok
    exact room
  | succ s ih =>
    rw [collectCurrent] at ok
    obtain ⟨head, hHead, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, hTail, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    exact ih (fun i => args i.succ) (interpretOn_sameRoom room hHead) hTail

/-- Recover the actual collection and the local identity of an analytic execution.
Source: `04-calculus.tex:197–209,223–241,623–652`. -/
theorem analytic_completed {s : ℕ} {G : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)}
    {args : Fin s → PacketFormula (d + 1) n m k} {R : RealPacketField Tag F n b}
    (ok : interpret Y B (.analytic s G U args) = some R) :
    ∃ Z : Arguments (CurrentState.initial Y B) s,
      collectCurrent s (fun i => interpretOn Y (args i)) (CurrentState.initial Y B) = some Z ∧
      Calculation.analyticStep (Z.change.next.cores 0) (fun i => Z.change.next.cores (Z.selected i)) G U R.core := by
  obtain ⟨out, computed, rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [interpretOn] at computed
  obtain ⟨Z, hZ, finish⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨last, completed, eq⟩ := Option.bind_eq_some_iff.mp finish
  cases Option.some.inj eq
  obtain ⟨Q, done, rfl, _⟩ := operation_done completed
  refine ⟨Z, hZ, ?_⟩
  change Calculation.analyticStep _ _ _ _ ((Z.change.next.append Q done).result Z.change.next).core
  rw [CurrentState.append_result]
  exact done.2.2.2.2

/-- Read the argument record from the successful collection in this execution. -/
def selectedAnalyticArguments {s : ℕ} {G : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)}
    {args : Fin s → PacketFormula (d + 1) n m k} {R : RealPacketField Tag F n b}
    (ok : interpret Y B (.analytic s G U args) = some R) :
    Arguments (CurrentState.initial Y B) s :=
  (collectCurrent s (fun i => interpretOn Y (args i)) (CurrentState.initial Y B)).get (by
    obtain ⟨Z, collected, _⟩ := analytic_completed ok
    rw [collected]
    rfl)

theorem selectedAnalyticArguments_spec {s : ℕ} {G : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)}
    {args : Fin s → PacketFormula (d + 1) n m k} {R : RealPacketField Tag F n b}
    (ok : interpret Y B (.analytic s G U args) = some R) :
    let Z := selectedAnalyticArguments ok
    collectCurrent s (fun i => interpretOn Y (args i)) (CurrentState.initial Y B) = some Z ∧
      Calculation.analyticStep (Z.change.next.cores 0) (fun i => Z.change.next.cores (Z.selected i)) G U R.core := by
  obtain ⟨Z, collected, rule⟩ := analytic_completed ok
  have selected : selectedAnalyticArguments ok = Z := Option.some.inj
    ((Option.some_get _).trans collected)
  change _ = some (selectedAnalyticArguments ok) ∧ _
  rw [selected]
  exact ⟨collected, rule⟩

/-- The selected arguments realize their formula values on the resulting common room. -/
theorem analytic_currentInputs {s : ℕ} {G : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)}
    {args : Fin s → PacketFormula (d + 1) n m k} {R : RealPacketField Tag F n b}
    (ok : interpret Y B (.analytic s G U args) = some R) :
    ∃ (S : CurrentState Tag F b d) (pick : Fin s → Fin (S.count + 1)),
      Calculation.analyticStep (S.cores 0) (fun i => S.cores (pick i)) G U R.core ∧
      ∀ i, EqOn (S.field (pick i)).value (value Y (args i)) (S.cores (pick i)).realDomain := by
  obtain ⟨Z, collected, rule⟩ := analytic_completed ok
  exact ⟨Z.change.next, Z.selected, rule,
    collectCurrent_values args (CurrentState.Change.same (CurrentState.initial Y B)) collected⟩

/-- A unary call reads the ordinary array of its sole argument from the original state. -/
theorem analytic_single_step {G : ComplexSpace 1 → ℂ} {U : Set (ComplexSpace 1)}
    {g : PacketFormula (d + 1) n m k} {Q R : RealPacketField Tag F n b}
    (input : interpret Y B g = some Q)
    (ok : interpret Y B (.analytic 1 G U (fun _ => g)) = some R) :
    ∃ C : PacketCore Tag F n b, Calculation.analyticStep C (fun _ => Q.core) G U R.core := by
  obtain ⟨Z, collected, rule⟩ := analytic_completed ok
  rw [collectCurrent] at collected
  obtain ⟨head, hHead, rest⟩ := Option.bind_eq_some_iff.mp collected
  obtain ⟨tail, hTail, eq⟩ := Option.bind_eq_some_iff.mp rest
  rw [collectCurrent] at hTail
  cases Option.some.inj hTail
  cases Option.some.inj eq
  let S := CurrentState.initial Y B
  have mapped : interpret Y B g = some (head.result S) := by
    change Option.map (CurrentState.Execution.result S) (interpretOn Y g S) = some (head.result S)
    rw [hHead]
    rfl
  have read : head.result S = Q := Option.some.inj (mapped.symm.trans input)
  let atSlot : Fin 1 → Fin (head.change.next.count + 1) :=
    Fin.cons head.slot (fun i : Fin 0 => i.elim0)
  have args : (fun i => head.change.next.cores (atSlot i)) = fun _ : Fin 1 => Q.core := by
    funext i
    rw [Subsingleton.elim i 0]
    exact congrArg RealPacketField.core read
  refine ⟨head.change.next.cores 0, ?_⟩
  change Calculation.analyticStep (head.change.next.cores 0) _ G U R.core
  rw [← args]
  exact rule

#print axioms interpretOn_sameRoom
#print axioms interpretOn_value
#print axioms analytic_currentInputs
#print axioms analytic_single_step

end Hilbert16.CleanRoom.PacketFormula
