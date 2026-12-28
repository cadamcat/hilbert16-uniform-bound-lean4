import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.ThroughFloors
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.AssignedPrefix
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparedReadings
import Hilbert16.CleanRoom.Tools.Sel.ComparisonOpening
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.LiftOpeningTracking
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.NonWidthStep
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.PrefixFloor
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.StableComparison
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.Sel.TrialGeometry
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.Retest.PrefixSupport
/-! # A prefix with scalings, thicknesses and no promotion, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:233–252,283–332,345–352,403–435,653–673`.  -/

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

theorem assignedPrefixSel.before_promotion (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate old order) [R.LowerRoomAcross fr R.referenceTransverse old.availableSource] [R.StartSlices]
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (large : old.availableSource ≤ pw) (one : 1 ≤ pw)
    {c : Change J.m J.k} (hc : C.changes[t]? = some c)
    (plain : ∀ d l (a : Space l) p v, c ≠ .promotion d a p v)
    (prev : ∀ budget, R.assignedPrefixSel fr pw (B + B) order accuracy t budget) (budget : ℕ) :
    R.assignedPrefixSel fr pw (B + B) order accuracy (t + 1) budget := by
  have double (ν) (bound : ν ∈ Factors.inventory J.F J.instructions C.changes) :
      ∀ᶠ i in atTop, R.referenceTransverse i ^ (B + B) ≤ monomialValue J.field ν (R.hit i) := by
    filter_upwards [(R.reference_scale calculus).1, low ν bound] with i hi hb
    exact (pow_le_pow_of_le_one hi.1.le hi.2 (Nat.le_add_right _ _)).trans hb
  by_cases ordinary : c.Structural
  · exact assignedPrefixSel.nonwidth (fr := fr) calculus moderate double large one hc ordinary prev budget
  cases c with
  | thickness =>
    obtain ⟨need, _, step⟩ := assignedPrefixSel.thickness (fr := fr) calculus moderate low hc pw order accuracy budget
    exact step (prev need)
  | scaling =>
    obtain ⟨need, _, step⟩ := assignedPrefixSel.scaling (fr := fr) calculus moderate low hc pw order accuracy budget
    exact step (prev need)
  | promotion => exact False.elim (plain _ _ _ _ _ rfl)
  | _ => exact False.elim (ordinary trivial)

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.before_promotion
