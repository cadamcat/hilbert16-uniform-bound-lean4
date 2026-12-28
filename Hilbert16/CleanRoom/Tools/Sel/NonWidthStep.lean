import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.NonWidthStep
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedPrefix
import Hilbert16.CleanRoom.Tools.Sel.PrefixAffine
import Hilbert16.CleanRoom.Tools.Sel.PrefixBlock
import Hilbert16.CleanRoom.Tools.Sel.PrefixRegular
import Hilbert16.CleanRoom.Tools.Sel.PrefixSample
import Hilbert16.CleanRoom.Tools.Sel.PrefixStore
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.Retest.PrefixSupport
/-! # Induction through the steps without a width, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:48–58,233–252,264–332,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw order accuracy t B : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {old : Powers}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 2300000 in

theorem assignedPrefixSel.nonwidth (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate old order) [R.LowerRoomAcross fr R.referenceTransverse old.availableSource] [R.StartSlices]
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (large : old.availableSource ≤ pw) (one : 1 ≤ pw)
    {c : Change J.m J.k} (hc : C.changes[t]? = some c) (plain : c.Structural)
    (prev : ∀ budget, R.assignedPrefixSel fr pw B order accuracy t budget) (budget : ℕ) :
    R.assignedPrefixSel fr pw B order accuracy (t + 1) budget := by
  cases c with
  | store f =>
    obtain ⟨need, _, step⟩ := assignedPrefixSel.store (fr := fr) calculus moderate low hc pw order accuracy budget one
    exact step (prev need)
  | narrow U W =>
    exact assignedPrefixSel.sample (fr := fr) calculus moderate large hc rfl (a := .narrow U W) rfl trivial (prev _)
  | select =>
    exact assignedPrefixSel.sample (fr := fr) calculus moderate large hc rfl (a := .select) rfl trivial (prev _)
  | adjust =>
    exact assignedPrefixSel.sample (fr := fr) calculus moderate large hc rfl (a := .adjust) rfl trivial (prev _)
  | affine b u M =>
    exact (assignedPrefixSel.affine calculus hc (le_max_left (order + accuracy) budget)
      (prev _)).weaken (le_max_right _ _)
  | regular =>
    obtain ⟨need, _, step⟩ := assignedPrefixSel.regular (fr := fr) calculus moderate low hc pw order accuracy budget one
    exact step (prev need)
  | block =>
    obtain ⟨need, _, step⟩ := assignedPrefixSel.block (fr := fr) calculus moderate low hc pw order accuracy budget one
    exact step (prev need)
  | restrict l => exact False.elim (moderate.1.2.1 l (List.mem_of_getElem? hc))
  | scaling | thickness | promotion => exact False.elim plain

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.nonwidth
