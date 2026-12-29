import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.TrackingChange
import Hilbert16.CleanRoom.SolveScalarNear
import Hilbert16.CleanRoom.OrdinaryPull
/-! # The width-one grouping of a completed scaling substitution -/

noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m k : ℕ}

namespace Change

/-- A performed scaling is also a thickness substitution with
power one and precisely its already corrected regular width. -/
def asThickness : Change m k → Change m k
  | .scaling (n := n) d b u ν strict _ _ corr =>
    .thickness b u ⟨(⟨ν,strict,.const 1⟩ : Width d (n+1) m k).corrected corr,1,Nat.one_pos⟩
  | c => c

@[simp] theorem asThickness_instructions (c : Change m k) :
    c.asThickness.instructions = c.instructions := by cases c <;> rfl

@[simp] theorem asThickness_costs (F : FlagSignature m k) (c : Change m k) :
    Factors.widthCosts F c.asThickness = Factors.widthCosts F c := by
  cases c <;> try rfl
  case scaling d b u ν strict l pos corr => cases corr <;> rfl

@[simp] theorem asThickness_inventory (F : FlagSignature m k) (ps : List Instruction)
    (cs : List (Change m k)) : Factors.inventory F ps (cs.map asThickness) = Factors.inventory F ps cs := by
  induction cs generalizing ps with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,Factors.inventory,Factors.change,asThickness_costs,asThickness_instructions,ih]

@[simp] theorem asThickness_instructions_list (cs : List (Change m k)) :
    (cs.map asThickness).flatMap Change.instructions = cs.flatMap Change.instructions := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [ih]

@[simp] theorem asThickness_shape_length (cs : List (Change m k)) :
    ((cs.map asThickness).filterMap Change.shape).length = (cs.filterMap Change.shape).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.filterMap_cons,List.filterMap_cons]
    cases c <;> simp only [asThickness,Change.shape,List.length_cons,ih]

@[simp] theorem asThickness_promotion_count (cs : List (Change m k)) :
    ((cs.map asThickness).filter (fun c => match c with | .promotion .. => true | _ => false)).length =
      (cs.filter (fun c => match c with | .promotion .. => true | _ => false)).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [asThickness,ih]

end Change

variable {T : Type} {n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

namespace Segment

/-- Use the width-one grouping of the same actually executed list.
Neither endpoint, any instruction, nor any input or reference map
is changed. -/
def asThickness (C : Segment X I E) : Segment X I E :=
  { C with
    changes := C.changes.map Change.asThickness
    expands := by rw [Change.asThickness_instructions_list]; exact C.expands }

@[simp] theorem asThickness_structuralIndex (C : Segment X I E) (j : ℕ) :
    C.asThickness.structuralIndex j=C.structuralIndex j := by
  change (((C.changes.map Change.asThickness).take j).filterMap Change.shape).length =
    ((C.changes.take j).filterMap Change.shape).length
  rw [← List.map_take,Change.asThickness_shape_length]

@[simp] theorem asThickness_boundary (C : Segment X I E) (j : ℕ) :
    C.asThickness.boundary j=C.boundary j := by
  change I.instructions.length + (((C.changes.map Change.asThickness).take j).flatMap Change.instructions).length =
    I.instructions.length + ((C.changes.take j).flatMap Change.instructions).length
  rw [← List.map_take,Change.asThickness_instructions_list]

@[simp] theorem asThickness_stage (C : Segment X I E) (j : ℕ) :
    C.asThickness.stage j=C.stage j := by simp [stage]

@[simp] theorem asThickness_inside (C : Segment X I E) (j : ℕ) :
    C.asThickness.inside j=C.inside j := by simp [inside]

@[simp] theorem asThickness_interval (C : Segment X I E) (a : ℕ) :
    C.asThickness.interval a=C.interval a := by
  have len : C.asThickness.changes.length = C.changes.length := by simp [asThickness]
  simp only [interval,len,asThickness_structuralIndex]
  rw [show C.asThickness.inside = C.inside from funext (C.asThickness_inside)]

end Segment

namespace Layout
variable {e r : ℕ} {C : Segment X I E}

end Layout

end Hilbert16.CleanRoom
