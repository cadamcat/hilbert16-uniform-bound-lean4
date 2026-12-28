import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixBuild
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The width-one grouping of a completed scaling substitution -/

set_option autoImplicit false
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

theorem asThickness_no_scaling (c : Change m k) : match c.asThickness with
    | .scaling .. => False
    | _ => True := by cases c <;> trivial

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

theorem asThickness_preserves (cs : List (Change m k)) (i j : InputPlace) :
    Change.preserves (cs.map asThickness) i j ↔ Change.preserves cs i j := by
  unfold Change.preserves
  induction cs generalizing i j with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.filterMap_cons,List.filterMap_cons]
    cases c <;> simp only [asThickness,Change.shape,Follows,Shape.keeps,ih]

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

theorem asThickness_restrict_mem (cs : List (Change m k)) (l : ℕ) :
    Change.restrict l ∈ cs.map asThickness ↔ Change.restrict l ∈ cs := by
  constructor
  · intro h
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp h
    cases c <;> simp [asThickness] at eq
    subst l
    exact hc
  · intro h
    exact List.mem_map.mpr ⟨.restrict l,h,rfl⟩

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

theorem asThickness_noRestriction (C : Segment X I E) (h : C.noRestriction) :
    C.asThickness.noRestriction := fun l hc => h l ((Change.asThickness_restrict_mem _ _).mp hc)

theorem asThickness_noScaling (C : Segment X I E) :
    ∀ (j : ℕ) (c : Change I.m I.k), C.asThickness.changes[j]? = some c →
      match c with | .scaling .. => False | _ => True := by
  intro j c h
  change (C.changes.map Change.asThickness)[j]? = some c at h
  rw [List.getElem?_map] at h
  obtain ⟨c',_,rfl⟩ := Option.map_eq_some_iff.mp h
  cases c' <;> trivial

theorem asThickness_valid (C : Segment X I E)
    (valid : ∀ j c, C.changes[j]? = some c → C.validChange j c) :
    ∀ (j : ℕ) (c : Change I.m I.k), C.asThickness.changes[j]? = some c → C.asThickness.validChange j c := by
  intro j c h
  change (C.changes.map Change.asThickness)[j]? = some c at h
  rw [List.getElem?_map] at h
  obtain ⟨c',hc,rfl⟩ := Option.map_eq_some_iff.mp h
  have old := valid j c' hc
  cases c' <;> try exact True.intro
  case thickness b u t =>
    simp only [validChange,Change.asThickness]
    rw [asThickness_stage]
    exact old
  case scaling d b u ν strict l positive corr =>
    obtain ⟨_,w,eq,reg,_⟩ := old
    simp only [validChange,Change.asThickness]
    rw [asThickness_stage]
    exact ⟨w,eq,reg⟩
  case promotion d b p corr =>
    simp only [validChange,Change.asThickness] at old ⊢
    rw [asThickness_stage,asThickness_structuralIndex]
    obtain ⟨correct,w,ξ,z,eq,eqξ,eqz,regular,first,l,mem,keep⟩ := old
    refine ⟨correct,w,ξ,z,eq,eqξ,eqz,regular,first,l,mem,?_⟩
    change Change.preserves ((C.changes.map Change.asThickness).take j) _ _
    rw [← List.map_take,Change.asThickness_preserves]
    exact keep

end Segment

namespace Layout
variable {e r : ℕ} {C : Segment X I E}

def asThickness (L : Layout C e r) : Layout C.asThickness e r :=
  { perm := L.perm
    old := L.old
    records := L.records
    exogenous := L.exogenous
    added := L.added
    disjoint := L.disjoint
    passive := fun i => (Change.asThickness_preserves _ _ _).mpr (L.passive i)
    free_records := L.free_records
    bounded_records := L.bounded_records }

theorem asThickness_regular (L : Layout C e r) (ok : L.Regular) :
    L.asThickness.Regular := by
  have count' := ok.count
  obtain ⟨hits,none,valid,count,jac⟩ := ok
  have h : C.asThickness.Hits :=
    ⟨hits.slots,hits.analytic,hits.inside,hits.current,hits.explicit,hits.values,hits.strict,hits.exact_hit⟩
  refine ⟨h,C.asThickness_noRestriction none,C.asThickness_valid valid,?_,jac⟩
  have eq : C.asThickness.promotionCount = C.promotionCount := by
    unfold Segment.promotionCount
    rw [show C.asThickness.changes=C.changes.map Change.asThickness from rfl]
    convert Change.asThickness_promotion_count C.changes using 1 <;> exact congrArg List.length (List.filter_congr (fun c _ => by cases c <;> rfl))
  rw [count',← eq]
  unfold Segment.promotionCount
  exact congrArg List.length (List.filter_congr (fun c _ => by cases c <;> rfl))

end Layout

#print axioms Change.asThickness_preserves
#print axioms Segment.asThickness_valid
#print axioms Layout.asThickness_regular

end Hilbert16.CleanRoom
