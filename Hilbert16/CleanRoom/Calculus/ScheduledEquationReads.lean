import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.PathCalibrationWindow
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.PreparedBoundedInside
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.PositiveBoundedCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledFullMarkedRate
/-! # The selected equation occurrences on a regular square

The old chart fixes the datum, carrier, and coherent response of
each retained equation. The negative rate comes from the scheduled
marked calculation on those occurrences. The same replies choose
the comparison graph and supply every finite equation request.
Source: `04-calculus.tex:42–77,199–241,407–432,494–537,663–694,795–939`. -/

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

end Regular

end ScheduledSourcedChart

end Hilbert16.CleanRoom.Route
