import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AssignedPrefix
import Hilbert16.CleanRoom.AssignedResult
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonCharge
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.NonWidthStep
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixFloor
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.Retest.PrefixSupport
/-! # A prefix with scalings, thicknesses and no promotion

Use the doubled lower power for all ordinary comparisons.
It covers each inverse inside a width as well as the old
charges. The common radius is chosen from the center powers
before choosing the orders of the reverse polynomials.
Source: `05-elimination.tex:233–252,283–332,345–352,403–435,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw order accuracy t B : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {old : Powers}

theorem assignedPrefix.before_promotion (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate old order)
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (large : old.availableSource ≤ pw) (one : 1 ≤ pw)
    {c : Change J.m J.k} (hc : C.changes[t]? = some c)
    (plain : ∀ d l (a : Space l) p v, c ≠ .promotion d a p v)
    (prev : ∀ budget, R.assignedPrefix pw (B + B) order accuracy t budget) (budget : ℕ) :
    R.assignedPrefix pw (B + B) order accuracy (t + 1) budget := by
  have double (ν) (bound : ν ∈ Factors.inventory J.F J.instructions C.changes) :
      ∀ᶠ i in atTop, R.referenceTransverse i ^ (B + B) ≤ monomialValue J.field ν (R.hit i) := by
    filter_upwards [(R.reference_scale calculus).1, low ν bound] with i hi hb
    exact (pow_le_pow_of_le_one hi.1.le hi.2 (Nat.le_add_right _ _)).trans hb
  by_cases ordinary : c.Structural
  · exact assignedPrefix.nonwidth calculus moderate double large one hc ordinary prev budget
  cases c with
  | thickness =>
    obtain ⟨need, _, step⟩ := assignedPrefix.thickness calculus moderate low hc pw order accuracy budget
    exact step (prev need)
  | scaling =>
    obtain ⟨need, _, step⟩ := assignedPrefix.scaling calculus moderate low hc pw order accuracy budget
    exact step (prev need)
  | promotion => exact False.elim (plain _ _ _ _ _ rfl)
  | _ => exact False.elim (ordinary trivial)

theorem assignedPrefix.through_floors (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate old order)
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (large : old.availableSource ≤ pw) (one : 1 ≤ pw)
    (length : t ≤ C.changes.length)
    (plain : ∀ d l (a : Space l) p v, Change.promotion d a p v ∉ C.changes.take t)
    (accuracy budget : ℕ) :
    R.assignedPrefix pw (B + B) order accuracy t budget := by
  induction t generalizing budget with
  | zero =>
    exact (assignedPrefix.start (B := B + B) (accuracy := accuracy) calculus moderate large one
      (le_max_left 2 budget)).weaken (le_max_right _ _)
  | succ t ih =>
    have get := List.getElem?_eq_getElem length
    rw [List.take_add_one, get, Option.toList_some] at plain
    refine assignedPrefix.before_promotion calculus moderate low large one get ?_ ?_ budget
    · rintro d l a p v eq
      exact plain d l a p v (List.mem_append_right _ (List.mem_singleton.mpr eq.symm))
    · exact fun b => ih (Nat.le_of_succ_le length)
        (fun _ _ _ _ _ h => plain _ _ _ _ _ (List.mem_append_left _ h)) b

theorem assignedPrefix.without_records (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate old order) (empty : r = 0) (accuracy budget : ℕ) :
    ∃ B, R.assignedPrefix (liftRadius old) (B + B) order accuracy C.changes.length budget := by
  obtain ⟨B, low⟩ := moderate.common_charge (R.reference_scale calculus).1
  refine ⟨B, assignedPrefix.through_floors calculus moderate low (le_max_left _ _)
    (by omega) le_rfl ?_ accuracy budget⟩
  rw [List.take_length]
  have zero := moderate.1.2.2.2.1.symm.trans empty
  have none := List.length_eq_zero_iff.mp zero
  intro d l a p v mem
  apply List.eq_nil_iff_forall_not_mem.mp none (Change.promotion d a p v)
  exact List.mem_filter.mpr ⟨mem, rfl⟩

#print axioms assignedPrefix.before_promotion
#print axioms assignedPrefix.through_floors
#print axioms assignedPrefix.without_records

end Hilbert16.CleanRoom.LiftRequest
