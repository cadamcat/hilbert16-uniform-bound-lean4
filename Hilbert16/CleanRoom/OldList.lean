import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawFormationState
import Hilbert16.EliminationCharts.PacketRestrictionComposition
/-! # A finite old list evaluated once

A finite list of formulas on the independent coordinates is evaluated once, in its order,
from the stored slots of the stage. Every later formula reads the product left by its
predecessors. The stored slots and all results are finally read on the last common product,
so one joint law holds for exactly these cores.
Source: `04-calculus.tex:34–77,210–241,1068–1105`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open PacketFormula

variable {Tag : Type} {m n k d s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Evaluate a finite list of formulas once, from the stored slots.
Source: `04-calculus.tex:210–241,1068–1087`. -/
def evaluateList (Y : Fin (d + 1) → RealPacketField Tag F n b) (B : PacketRegimeWitness (Y 0).core)
    (fs : Fin s → PacketFormula (d + 1) n m k) : Option (Arguments (CurrentState.initial Y B) s) :=
  collectCurrent s (fun i => interpretOn Y (fs i)) (CurrentState.initial Y B)

variable {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {fs : Fin s → PacketFormula (d + 1) n m k}

/-- The slot of an entry in the product left by the evaluation. -/
def evaluatedSlot (Z : Arguments (CurrentState.initial Y B) s) :
    Fin (d + 1 + s) → Fin (Z.change.next.count + 1) :=
  Fin.append (fun i : Fin (d + 1) => Z.change.keep i) Z.selected

/-- The stored slots followed by the results of the list, all in the last common product.
Source: `04-calculus.tex:210–241,1068–1087`. -/
def evaluatedList (Z : Arguments (CurrentState.initial Y B) s) (i : Fin (d + 1 + s)) :
    RealPacketField Tag F n b :=
  Z.change.next.field (evaluatedSlot Z i)

theorem evaluatedSlot_stored (Z : Arguments (CurrentState.initial Y B) s) (i : Fin (d + 1)) :
    evaluatedSlot Z (Fin.castAdd s i) = Z.change.keep i := Fin.append_left _ _ i

theorem evaluatedSlot_result (Z : Arguments (CurrentState.initial Y B) s) (i : Fin s) :
    evaluatedSlot Z (Fin.natAdd (d + 1) i) = Z.selected i := Fin.append_right _ _ i

theorem evaluatedSlot_zero (Z : Arguments (CurrentState.initial Y B) s) : evaluatedSlot Z 0 = 0 := by
  rw [show (0 : Fin (d + 1 + s)) = Fin.castAdd s 0 from Fin.ext rfl, evaluatedSlot_stored]
  exact Z.change.keep_zero

/-- One joint law holds for exactly the stored slots and results of the evaluation.
Source: `04-calculus.tex:46–77,210–241`. -/
theorem evaluatedList_listed (ready : RawReady Y) (Z : Arguments (CurrentState.initial Y B) s) :
    JointGrowth.Recorded (evaluatedList Z 0).core (fun i => (evaluatedList Z i).core) := by
  have joint := (Z.change.listed ready.1).select (evaluatedSlot Z)
  unfold evaluatedList
  rw [evaluatedSlot_zero]
  exact joint

/-- All entries of the evaluated list have one real domain. -/
theorem evaluatedList_domain (ready : RawReady Y) {Z : Arguments (CurrentState.initial Y B) s}
    (ok : evaluateList Y B fs = some Z) (i : Fin (d + 1 + s)) :
    (evaluatedList Z i).core.realDomain = (evaluatedList Z 0).core.realDomain := by
  have room := collectCurrent_sameRoom fs (S := CurrentState.initial Y B) ready.2.2.2 ok
  exact (room (evaluatedSlot Z i)).trans (room (evaluatedSlot Z 0)).symm

/-- A stored slot keeps its value function. -/
theorem evaluatedList_stored_value (Z : Arguments (CurrentState.initial Y B) s) (i : Fin (d + 1)) :
    (evaluatedList Z (Fin.castAdd s i)).value = (Y i).value := by
  unfold evaluatedList
  rw [evaluatedSlot_stored]
  exact Z.change.value i

/-- Each result has the value of its formula on the last common room.
Source: `04-calculus.tex:223–241,1068–1087`. -/
theorem evaluatedList_result_value {Z : Arguments (CurrentState.initial Y B) s}
    (ok : evaluateList Y B fs = some Z) (i : Fin s) :
    EqOn (evaluatedList Z (Fin.natAdd (d + 1) i)).value (value Y (fs i))
      (evaluatedList Z (Fin.natAdd (d + 1) i)).core.realDomain := by
  unfold evaluatedList
  rw [evaluatedSlot_result]
  exact collectCurrent_values fs (CurrentState.Change.same (CurrentState.initial Y B)) ok i

/-- The context of the evaluated list restricts the context of the stage. -/
theorem evaluatedList_context (Z : Arguments (CurrentState.initial Y B) s) :
    PacketRestriction (Y 0).core (evaluatedList Z 0).core := by
  unfold evaluatedList
  rw [evaluatedSlot_zero]
  exact Z.change.context

/-- Every entry restricts the context of the stage. -/
theorem evaluatedList_restriction (ready : RawReady Y) {Z : Arguments (CurrentState.initial Y B) s}
    (ok : evaluateList Y B fs = some Z) (i : Fin (d + 1 + s)) :
    PacketRestriction (Y 0).core (evaluatedList Z i).core :=
  packetRestriction_comp Z.change.context
    (CurrentState.compatible (Z.change.listed ready.1)
      (collectCurrent_sameRoom fs (S := CurrentState.initial Y B) ready.2.2.2 ok) (evaluatedSlot Z i))

private theorem recut_of_domains (C : PacketCore Tag F n b) {U : Set (Space n)} {V : Set (Space k)}
    (inside : Inside C U V) (u : U = C.ordinaryDomain) (v : V = C.freeDomain) :
    recut C U V inside = C := by
  subst U V
  exact recut_self C inside

private theorem product_domains {C D : PacketCore Tag F n b} {x : Space (n + k)}
    (hx : x ∈ C.realDomain) (same : D.realDomain = C.realDomain) :
    C.ordinaryDomain = D.ordinaryDomain ∧ C.freeDomain = D.freeDomain := by
  let v : Space k := fun j => x (Fin.natAdd n j)
  have hv : v ∈ C.freeDomain := ((C.real_domain_product x).mp hx).2
  have both (t : Space n) (w : Space k) :
      t ∈ C.ordinaryDomain ∧ w ∈ C.freeDomain ↔ t ∈ D.ordinaryDomain ∧ w ∈ D.freeDomain := by
    have eq : Fin.append t w ∈ C.realDomain ↔ Fin.append t w ∈ D.realDomain := by rw [same]
    simpa only [Fin.append_left, Fin.append_right] using
      (C.real_domain_product (Fin.append t w)).symm.trans (eq.trans (D.real_domain_product (Fin.append t w)))
  have hv' : v ∈ D.freeDomain := ((both b v).mp ⟨C.ordinary_contains, hv⟩).2
  refine ⟨Set.ext fun t => ⟨fun h => ((both t v).mp ⟨h, hv⟩).1, fun h => ((both t v).mpr ⟨h, hv'⟩).1⟩,
    Set.ext fun w => ⟨fun h => ((both b w).mp ⟨C.ordinary_contains, h⟩).2,
      fun h => ((both b w).mpr ⟨D.ordinary_contains, h⟩).2⟩⟩

/-- A stored slot of the evaluated list is the slot itself on the last common room, with its
trees, raws, determinations and backgrounds unchanged.
Source: `04-calculus.tex:223–241`. -/
theorem evaluatedList_stored_core (Z : Arguments (CurrentState.initial Y B) s) (i : Fin (d + 1)) :
    ∃ inside : Inside (Y i).core (evaluatedList Z (Fin.castAdd s i)).core.ordinaryDomain
        (evaluatedList Z (Fin.castAdd s i)).core.freeDomain,
      (evaluatedList Z (Fin.castAdd s i)).core = recut (Y i).core _ _ inside := by
  unfold evaluatedList
  rw [evaluatedSlot_stored]
  let C := Z.change.next.cores (Z.change.keep i)
  have own : Inside C C.ordinaryDomain C.freeDomain :=
    ⟨C.ordinaryDomain_open, C.ordinary_contains, C.freeDomain_open,
      fun x hx => (C.real_domain_product x).mpr hx⟩
  obtain ⟨prior, same⟩ := Z.change.retained i own
  exact ⟨prior, (recut_self C own).symm.trans same⟩

/-- The context of the evaluated list keeps the positivity of the context of the stage. -/
theorem evaluatedList_context_positive (pos : (Y 0).Positive)
    (Z : Arguments (CurrentState.initial Y B) s) : (evaluatedList Z 0).Positive := by
  obtain ⟨inside, same⟩ := evaluatedList_stored_core Z 0
  change (evaluatedList Z (Fin.castAdd s 0)).core.tree.array.IsPositive
  rw [same]
  exact pos

/-- The empty list leaves the stored slots untouched. -/
theorem evaluatedList_empty {fs : Fin 0 → PacketFormula (d + 1) n m k}
    {Z : Arguments (CurrentState.initial Y B) 0} (ok : evaluateList Y B fs = some Z) (i : Fin (d + 1)) :
    evaluatedList Z (Fin.castAdd 0 i) = Y i := by
  unfold evaluateList at ok
  rw [collectCurrent] at ok
  cases Option.some.inj ok
  unfold evaluatedList
  rw [evaluatedSlot_stored]
  rfl

/-- The empty list is always evaluated. -/
theorem evaluateList_empty (fs : Fin 0 → PacketFormula (d + 1) n m k) :
    (evaluateList Y B fs).isSome := rfl

/-- A bounded formula has a positive result, also after later formulas shorten its room. -/
private theorem collected_positive (pos : ∀ i, (Y i).Positive) {r : ℕ}
    (gs : Fin r → PacketFormula (d + 1) n m k) (P : (CurrentState.initial Y B).Change) {Z : Arguments P.next r}
    (ok : collectCurrent r (fun i => interpretOn Y (gs i)) P.next = some Z) (i : Fin r)
    (bounded : BoundedNear B.point b (value Y (gs i))) : (Z.change.next.field (Z.selected i)).Positive := by
  classical
  induction r generalizing P with
  | zero => exact i.elim0
  | succ r ih =>
    rw [collectCurrent] at ok
    obtain ⟨head, hHead, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, hTail, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    induction i using Fin.cases with
    | succ i => exact ih (fun i => gs i.succ) (CurrentState.Change.thenChange _ P head.change) hTail i bounded
    | zero =>
      suffices positive : (head.change.next.cores head.slot).tree.array.IsPositive by
        have tree := CurrentState.Change.kept_tree _ tail.change head.slot
        change (tail.change.next.cores (tail.change.keep head.slot)).tree.array.IsPositive
        rw [tree]
        exact positive
      by_cases base : ∃ j, gs 0 = .base j
      · obtain ⟨j, eq⟩ := base
        rw [eq] at hHead
        change some (P.next.lookup j) = some head at hHead
        cases Option.some.inj hHead
        change (P.next.cores (P.next.original j)).tree.array.IsPositive
        rw [show P.next.original j = P.keep j from congrFun P.original j, CurrentState.Change.kept_tree _ P j]
        exact pos j
      · obtain ⟨before, _, Q, done, _, read, _⟩ :=
          interpretOn_completed Y (gs 0) (fun j hj => base ⟨j, hj⟩) hHead
        change (head.result P.next).core.tree.array.IsPositive
        rw [read]
        apply done.2.2.2.1
        obtain ⟨ρ, M, hρ, hM, tailBound⟩ := bounded
        have tail' : ∀ᶠ a in atTop, ∀ t ∈ Metric.ball b ρ,
            |value Y (gs 0) (Fin.append t (fun j => B.point a (Fin.natAdd n j)))| ≤ M := tailBound
        have first : StrictMono (fun a : ℕ => a + P.skipped) := fun _ _ h => Nat.add_lt_add_right h _
        have second : StrictMono (fun a : ℕ => a + before.skipped) := fun _ _ h => Nat.add_lt_add_right h _
        have moved := (first.tendsto_atTop.comp second.tendsto_atTop).eventually tail'
        refine ⟨ρ, M, hρ, hM, moved.mono fun a ha t near => ?_⟩
        rw [before.points, P.points]
        exact ha t near

/-- Each entry of the evaluated list keeps the complete receipt of its own formula.
Source: `04-calculus.tex:185–241,561–586,1068–1087`. -/
theorem evaluatedList_result (ready : Ready Y) {Z : Arguments (CurrentState.initial Y B) s}
    (ok : evaluateList Y B fs = some Z) (i : Fin s) :
    Result (fun j => (Y j).core) B (value Y (fs i)) (evaluatedList Z (Fin.natAdd (d + 1) i)) := by
  let R := evaluatedList Z (Fin.natAdd (d + 1) i)
  have same (j : Fin (d + 1 + s)) : (evaluatedList Z j).core.ordinaryDomain = R.core.ordinaryDomain ∧
      (evaluatedList Z j).core.freeDomain = R.core.freeDomain := by
    have nonempty : ∃ x, x ∈ (evaluatedList Z j).core.realDomain := by
      unfold evaluatedList
      have at0 := collectCurrent_sameRoom fs (S := CurrentState.initial Y B) ready.2.2.2 ok (evaluatedSlot Z j)
      exact ⟨_, at0.symm.subset (Z.change.next.regime.admissible 0)⟩
    obtain ⟨x, hx⟩ := nonempty
    exact product_domains hx ((evaluatedList_domain ready.raw ok _).trans
      (evaluatedList_domain ready.raw ok j).symm)
  have stored (j : Fin (d + 1)) : ∃ inside : Inside (Y j).core R.core.ordinaryDomain R.core.freeDomain,
      (evaluatedList Z (Fin.castAdd s j)).core = recut (Y j).core _ _ inside := by
    obtain ⟨inside, eq⟩ := evaluatedList_stored_core Z j
    obtain ⟨hu, hv⟩ := same (Fin.castAdd s j)
    revert inside
    rw [hu, hv]
    exact fun inside eq => ⟨inside, eq⟩
  let inside (j : Fin (d + 1)) := (stored j).choose
  have kept (j : Fin (d + 1)) : (evaluatedList Z (Fin.castAdd s j)).core = recut (Y j).core _ _ (inside j) :=
    (stored j).choose_spec
  have joint := (evaluatedList_listed ready.raw Z).select
    (Fin.snoc (Fin.castAdd s) (Fin.natAdd (d + 1) i) : Fin (d + 1 + 1) → Fin (d + 1 + s))
  have visible : ((fun j => (evaluatedList Z j).core) ∘
      (Fin.snoc (Fin.castAdd s) (Fin.natAdd (d + 1) i) : Fin (d + 1 + 1) → Fin (d + 1 + s))) =
        Fin.snoc (fun j => recut (Y j).core R.core.ordinaryDomain R.core.freeDomain (inside j)) R.core := by
    funext j
    induction j using Fin.lastCases with
    | last => simp only [Function.comp_apply, Fin.snoc_last, R]
    | cast j => simpa only [Function.comp_apply, Fin.snoc_castSucc] using kept j
  have context : (evaluatedList Z 0).core = recut (Y 0).core R.core.ordinaryDomain R.core.freeDomain (inside 0) := by
    rw [show (0 : Fin (d + 1 + s)) = Fin.castAdd s 0 from Fin.ext rfl]
    exact kept 0
  rw [visible, context] at joint
  refine ⟨evaluatedList_restriction ready.raw ok _, ⟨inside, joint⟩, evaluatedList_result_value ok i, fun bounded => ?_⟩
  have positive := collected_positive ready.2.1 fs
    (CurrentState.Change.same (CurrentState.initial Y B)) ok i bounded
  change (evaluatedList Z (Fin.natAdd (d + 1) i)).Positive
  unfold evaluatedList
  rw [evaluatedSlot_result]
  exact positive

#print axioms evaluatedList_listed
#print axioms evaluatedList_domain
#print axioms evaluatedList_stored_core
#print axioms evaluatedList_result

end Hilbert16.CleanRoom.Stage
