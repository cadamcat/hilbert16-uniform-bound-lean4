import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AssignedPrefix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixAffine
import Hilbert16.CleanRoom.PrefixBlock
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixRegular
import Hilbert16.CleanRoom.PrefixSample
import Hilbert16.CleanRoom.PrefixStore
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.Retest.PrefixSupport
/-! # Induction through the steps without a width

Take the finite order required by each following step
before the preceding segment is lifted. The square block
can include arbitrarily many stores. A restriction to the
zero section is excluded by the full-dimensional layout.
Source: `05-elimination.tex:48–58,233–252,264–332,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw order accuracy t B : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {old : Powers}

set_option maxHeartbeats 2300000 in
theorem assignedPrefix.nonwidth (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate old order)
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (large : old.availableSource ≤ pw) (one : 1 ≤ pw)
    {c : Change J.m J.k} (hc : C.changes[t]? = some c) (plain : c.Structural)
    (prev : ∀ budget, R.assignedPrefix pw B order accuracy t budget) (budget : ℕ) :
    R.assignedPrefix pw B order accuracy (t + 1) budget := by
  cases c with
  | store f =>
    obtain ⟨need, _, step⟩ := assignedPrefix.store calculus moderate low hc pw order accuracy budget one
    exact step (prev need)
  | narrow U W =>
    exact assignedPrefix.sample calculus moderate large hc rfl (a := .narrow U W) rfl trivial (prev _)
  | select =>
    exact assignedPrefix.sample calculus moderate large hc rfl (a := .select) rfl trivial (prev _)
  | adjust =>
    exact assignedPrefix.sample calculus moderate large hc rfl (a := .adjust) rfl trivial (prev _)
  | affine b u M =>
    exact (assignedPrefix.affine calculus hc (le_max_left (order + accuracy) budget)
      (prev _)).weaken (le_max_right _ _)
  | regular =>
    obtain ⟨need, _, step⟩ := assignedPrefix.regular calculus moderate low hc pw order accuracy budget one
    exact step (prev need)
  | block =>
    obtain ⟨need, _, step⟩ := assignedPrefix.block calculus moderate low hc pw order accuracy budget one
    exact step (prev need)
  | restrict l => exact False.elim (moderate.1.2.1 l (List.mem_of_getElem? hc))
  | scaling | thickness | promotion => exact False.elim plain

theorem assignedPrefix.through_nonwidth (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate old order)
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (large : old.availableSource ≤ pw) (one : 1 ≤ pw)
    (length : t ≤ C.changes.length) (plain : ∀ c ∈ C.changes.take t, c.Structural)
    (accuracy budget : ℕ) :
    R.assignedPrefix pw B order accuracy t budget := by
  induction t generalizing budget with
  | zero =>
    exact (assignedPrefix.start (B := B) (accuracy := accuracy) calculus moderate large one
      (le_max_left 2 budget)).weaken (le_max_right _ _)
  | succ t ih =>
    have get := List.getElem?_eq_getElem length
    rw [List.take_add_one, get, Option.toList_some] at plain
    exact assignedPrefix.nonwidth calculus moderate low large one get
      (plain _ (List.mem_append_right _ (List.mem_singleton_self _)))
      (fun b => ih (Nat.le_of_succ_le length)
        (fun c hc => plain c (List.mem_append_left _ hc)) b) budget

#print axioms assignedPrefix.nonwidth
#print axioms assignedPrefix.through_nonwidth

end Hilbert16.CleanRoom.LiftRequest
