import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.PositiveBoundedCleanup
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveNegativeAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.PreparedSquareUniformNegativeSelection
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledFullMarkedRate
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SelectedWindowNativeReply
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The selected equation occurrences on a regular square

The old chart fixes the datum, carrier, and coherent response of
each retained equation. The negative rate comes from the scheduled
marked calculation on those occurrences. The same replies choose
the comparison graph and supply every finite equation request.
Source: `04-calculus.tex:42–77,199–241,407–432,494–537,663–694,795–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.FramePolynomial

variable {Tag : Type} {m n k v q : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {L : Fin v → FrameAtom C}

theorem rebaseRooms_of_receipts {D : PacketData C} (data : DatumReceipts D) :
    RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True := by
  intro R old certified Q later kept range fit background
  obtain ⟨W, refines, extension, fits, keeps, collar, shift, positive, bound, move⟩ :=
    data.2.2.1 R old certified Q later kept range fit background
  refine ⟨W, refines, extension, fits, keeps, collar, shift, positive, bound, fun s hs => ?_⟩
  obtain ⟨T, states, floor, successor, names, clock, phase, certifiedT, grows, rooms⟩ := move s hs
  exact ⟨T, states, floor, successor, names, clock, phase, certifiedT, grows, fun _ => rooms⟩

namespace ScheduledSourcedChart

def BoundedMember (H : ScheduledSourcedChart V near order L) (i : Fin v) : Prop :=
  ∀ lead, InsideCoreMarkWith .bounded (some lead) (H.datum i) (H.paths i) V.mark

theorem boundedReads (H : ScheduledSourcedChart V near order L) (i : Fin v)
    (positive : (L i).core.tree.array.IsPositive) (bounded : H.BoundedMember i) :
    SelectedBoundedPreparedRepliesInReservedClasses (H.datum i) (H.paths i) V.mark :=
  selectedBoundedPreparedRepliesInReservedClasses_of_replies
    (positiveAngularRepliesBounded_of_partsAfter (H.forward i)
      (negativeCoreAskedAfter_of_rate ((H.cleanup i positive).comparisonRate)) bounded)
    (H.forward i) (H.calibrated i) (rebaseRooms_of_receipts (H.data i)) positive (H.law.zero_pruned i)
    (H.prepared i positive)

section Regular

variable {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V₀ : ServedChart S.context} {N : ℕ → Set (ComplexSpace (n + q))}
  {members : Fin v → FrameAtom S.context}

theorem selectGraphAt (H : ScheduledSourcedChart V₀ N order members)
    (pick : Fin q → Fin v) (equations : ∀ i, (members (pick i)).core = S.tuple.core i)
    (reads : ∀ i, (members (pick i)).core.tree.array.IsPositive →
      SelectedBoundedPreparedRepliesInReservedClasses (H.datum (pick i)) (H.paths (pick i)) V₀.mark)
    {weight : ℝ} (weight0 : 0 ≤ weight) :
    ∃ choice : PreparedSquareSheetSelection (S := S) V₀ weight,
      ∀ words, NativeWindowEquationSelections S V₀.toWideChart choice.sheets.old choice.sheets.power words := by
  have occurrence (i : Fin q) : ∃ (D : PacketData (S.tuple.core i))
      (T : RoomComplexPathSupply (S.tuple.core i) D),
      FullForwardData D ∧ CarriedOn D V₀.chart V₀.power ∧
      SelectedBoundedPreparedRepliesInReservedClasses D T V₀.mark := by
    have positive : (members (pick i)).core.tree.array.IsPositive := by
      rw [equations i, S.equations i]
      exact P.positive i
    rw [← equations i]
    refine ⟨H.datum (pick i), H.paths (pick i), (H.data _).2.2.2.2, ?_,
      reads i positive⟩
    unfold CarriedOn
    rw [H.carriers]
    exact ⟨rfl, rfl, rfl⟩
  choose D paths full carried native using occurrence
  obtain ⟨depth, frames⟩ := H.law.windows.nativeFrameClasses (S := S)
  obtain ⟨choice⟩ := nonempty_preparedSquareSheetSelection_of_selectedReplies H.law.service weight0 frames
    D paths full (fun i _ {_} _ held => (carried i).carries held) native
  refine ⟨choice, fun words => ?_⟩
  rw [choice.mark, choice.power]
  exact nativeWindowEquationSelections_of_boundedPreparedReplies words (fun _ => 1) (fun _ => one_pos)
    D paths full carried native

theorem selectGraph (H : ScheduledSourcedChart V₀ N order members)
    (pick : Fin q → Fin v) (equations : ∀ i, (members (pick i)).core = S.tuple.core i)
    (bounded : ∀ i, H.BoundedMember (pick i)) {weight : ℝ} (weight0 : 0 ≤ weight) :
    ∃ choice : PreparedSquareSheetSelection (S := S) V₀ weight,
      ∀ words, NativeWindowEquationSelections S V₀.toWideChart choice.sheets.old choice.sheets.power words :=
  H.selectGraphAt pick equations (fun i positive => H.boundedReads _ positive (bounded i)) weight0

end Regular

#print axioms rebaseRooms_of_receipts
#print axioms boundedReads
#print axioms selectGraph

end ScheduledSourcedChart

end Hilbert16.CleanRoom.Route
