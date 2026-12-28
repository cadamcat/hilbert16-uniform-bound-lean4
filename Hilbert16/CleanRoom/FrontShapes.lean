import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontUniqueness
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.Retest.PrefixSupport
/-! # The shape of a replayed change

Read the output base and the size of the implicit block
from the final instruction of the change. A visible scaling
is replayed as a thickness with power one. The old shape
and the fresh transverse base now determine the new shape.
Source: `05-elimination.tex:233–239,254–269,319–332,408–418,970–978`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k m' k' n l : ℕ}

def Transverse.baseValue {m k e : ℕ} : Transverse m k e → ℝ
  | .thickness _ u _ => u 0
  | .promotion .. => 0

abbrev OrdinaryBase := Σ n : ℕ, Space n

def OrdinaryBase.front (u : ℝ) (x : OrdinaryBase) : OrdinaryBase :=
  ⟨x.1 + 1, Fin.cons u x.2⟩

def Instruction.outputBase : Instruction → Option (OrdinaryBase × ℕ)
  | .affine _ b _ => some (⟨_, b⟩, 0)
  | .solve (q := q) b _ _ => some (⟨_, b⟩, q)
  | _ => none

def Shape.outputBase : Shape m k → Option (OrdinaryBase × ℕ)
  | .affine _ c _ => some (⟨_, c⟩, 0)
  | .block (q := q) b _ => some (⟨_, b⟩, q)
  | .regular b _ w => some (⟨_, Fin.append b w⟩, 1)
  | .thickness b u .. | .scaling b u .. => some (⟨_, Fin.append b u⟩, 1)
  | .promotion b _ => some (⟨_, b⟩, 1)
  | .restrict _ => none

theorem Change.outputBase {c : Change m k} {a : Shape m k} (h : c.shape = some a) :
    c.instructions.getLast?.bind Instruction.outputBase = a.outputBase := by
  cases c <;> cases h <;> try rfl
  rw [Change.instructions, Replacement.system_one_solve]
  rfl

def Shape.written : Shape m k → Prop
  | .scaling .. => False
  | _ => True

def Shape.replayed (u : ℝ) (a : Shape m k) (b : Shape m' k') : Prop :=
  a.lifted b ∧ b.written ∧
  b.outputBase = a.outputBase.map (fun x => (OrdinaryBase.front u x.1, x.2))

private theorem base_eq {x : Space n} {y : Space l}
    (h : (⟨n, x⟩ : OrdinaryBase) = ⟨l, y⟩) : n = l ∧ HEq x y :=
  ⟨congrArg Sigma.fst h, Sigma.mk.inj h |>.2⟩

private theorem base_eq_append {x : Space n} {y : Space l} {a b : Space 1}
    (h : (⟨n + 1, Fin.append x a⟩ : OrdinaryBase) = ⟨l + 1, Fin.append y b⟩) :
    n = l ∧ HEq x y := by
  obtain ⟨len, eq⟩ := base_eq h
  obtain rfl := Nat.succ.inj len
  refine ⟨rfl, heq_of_eq (funext fun i => ?_)⟩
  simpa only [Fin.append_left] using congrFun (eq_of_heq eq) (Fin.castAdd 1 i)

set_option maxHeartbeats 2400000 in
theorem Shape.replayed.unique {a : Shape m k} {b c : Shape m' k'} {u : ℝ}
    (left : Shape.replayed u a b) (right : Shape.replayed u a c) :
    b = c := by
  obtain ⟨hl, wl, ol⟩ := left
  obtain ⟨hr, wr, oright⟩ := right
  have same := ol.trans oright.symm
  clear ol oright
  cases a <;> cases b <;> try exact False.elim hl
  all_goals try exact False.elim wl
  all_goals cases c <;> try exact False.elim hr
  all_goals try exact False.elim wr
  all_goals simp only [Shape.outputBase, Option.some.injEq, Prod.mk.injEq] at same
  · obtain ⟨rfl, e⟩ := base_eq same.1
    obtain rfl := eq_of_heq e
    obtain ⟨_, keep, x⟩ := hl
    obtain ⟨_, keep', y⟩ := hr
    obtain ⟨rfl, rfl⟩ := x.unique_at_output y keep keep'
    rfl
  · obtain ⟨rfl, e⟩ := base_eq_append same.1
    obtain rfl := eq_of_heq e
    obtain ⟨rfl, rfl⟩ := hl
    obtain ⟨rfl, rfl⟩ := hr
    rfl
  · obtain ⟨rfl, e⟩ := base_eq same.1
    obtain rfl := eq_of_heq e
    obtain rfl := same.2
    have root := eq_of_heq (HEq.trans (HEq.symm hl) hr)
    cases root
    rfl
  · obtain ⟨rfl, e⟩ := base_eq_append same.1
    obtain rfl := eq_of_heq e
    obtain ⟨rfl, ex, rfl⟩ := hl
    obtain ⟨rfl, ey, rfl⟩ := hr
    obtain rfl := eq_of_heq (ex.symm.trans ey)
    rfl
  · obtain ⟨rfl, e⟩ := base_eq_append same.1
    obtain rfl := eq_of_heq e
    obtain ⟨rfl, ex, rfl⟩ := hl
    obtain ⟨rfl, ey, rfl⟩ := hr
    obtain rfl := eq_of_heq (ex.symm.trans ey)
    rfl
  · obtain ⟨rfl, e⟩ := base_eq same.1
    obtain rfl := eq_of_heq e
    obtain ⟨ex, _, chain⟩ := hl
    obtain ⟨ey, _, chain'⟩ := hr
    obtain rfl := chain.unique chain' (eq_of_heq (ex.symm.trans ey))
    rfl

theorem Shape.replayed.list_unique {as : List (Shape m k)} {bs cs : List (Shape m' k')} {u : ℝ}
    (left : List.Forall₂ (Shape.replayed u) as bs)
    (right : List.Forall₂ (Shape.replayed u) as cs) : bs = cs := by
  induction left generalizing cs with
  | nil => cases right; rfl
  | cons h _ ih =>
    cases right with
    | cons h' rest => rw [h.unique h', ih rest]

#print axioms Change.outputBase
#print axioms Shape.replayed.unique
#print axioms Shape.replayed.list_unique

end Hilbert16.CleanRoom
