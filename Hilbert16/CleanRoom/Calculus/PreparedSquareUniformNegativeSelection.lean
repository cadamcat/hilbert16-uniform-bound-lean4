import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.PositiveBoundedCleanup
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveNegativeAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
import Hilbert16.CleanRoom.Calculus.PreparedRepliesFromUniformValues
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SelectedWindowNativeReply
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.UniformNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The prepared square on its selected equation datums -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {near : ℕ → Set (ComplexSpace (n + q))}

/-- The native reply ingredients on the selected old chart for one
actual equation. The inside estimate and the reserved working classes
are at the datum whose negative-prefix values the cleanup reads.
Source: `04-calculus.tex:42–77,199–241,417–429,494–537,795–869`. -/
structure PreparedSquareEquationDatum (S : RealSquarePacketSystem P)
    (V : ServedChart S.context) (e : Fin q) where
  datum : PacketData (S.tuple.core e)
  supply : RoomComplexPathSupply (S.tuple.core e) datum
  receipts : DatumReceipts datum
  carries : ∀ (Q : PacketRequest m (n + q) k (Fin.append b u)) {ι : Type}
    (B : ControlledPacketTests F (Fin.append b u)
      ((datum.plan Q).working.familyAdmission (datum.familyReserve Q) (datum.familyReserve_nonnegative Q)) ι),
    ChartCarries V.chart V.power B → datum.carrier.Carries B
  forward : ForwardContinuation datum supply
  prepared : PreparedRetainedReplyInputsInReservedClasses datum supply
  rebase : Hilbert16.FramePolynomial.RebaseWithRoomInclusions datum.availability
    datum.uniform_forward_anchors.rateConstant datum.uniform_forward_anchors.growthBound
    datum.uniform_forward_anchors.certified True
  certified : CertifiedBoundedThrough datum V.mark
  pruned : ZeroPrefixPruned (S.tuple.core e)
  inside : ∀ lead, InsideCoreMarkWith .bounded (some lead) datum supply V.mark

/-- The original equation datum supplies the reserved reply at the same
mark for both comparison and pullback.
Source: `04-calculus.tex:417–429,494–537,839–869`. -/
theorem PreparedSquareEquationDatum.selectedReplies {e : Fin q}
    (selected : PreparedSquareEquationDatum S V e)
    (negative : NegativeCoreAskedAfter selected.datum selected.supply V.mark) :
    SelectedBoundedPreparedRepliesInReservedClasses selected.datum selected.supply V.mark := by
  have positive : (S.tuple.core e).tree.array.IsPositive := by
    rw [S.equations e]
    exact P.positive e
  exact selectedBoundedPreparedRepliesInReservedClasses_of_replies
    (positiveAngularRepliesBounded_of_partsAfter selected.forward negative selected.inside)
    selected.forward selected.certified selected.rebase positive selected.pruned selected.prepared

/-- The selected equation datums give one graph and its comparison. Each
later finite word set reads the same equations at that graph's marks
and power, with the bounds on the selected datum reserves.
Source: `04-calculus.tex:42–77,197–241,417–429,494–537,663–694,795–1004`. -/
private theorem exists_preparedSquareSheetSelection_of_negativeCore
    (services : ReserveDraft.PreparedRoomServices V near) {weight : ℝ} (weight0 : 0 ≤ weight)
    {depth : RayDepth V.chart}
    (frames : NativeWindowFrameClasses V.toWideChart V.mark V.order V.power depth)
    (selected : ∀ e, PreparedSquareEquationDatum S V e)
    (negative : ∀ e, NegativeCoreAskedAfter (selected e).datum (selected e).supply V.mark) :
    ∃ choice : PreparedSquareSheetSelection (S := S) V weight,
      ∀ words, NativeWindowEquationSelections S V.toWideChart choice.sheets.old choice.sheets.power words := by
  have full (e : Fin q) : FullForwardData (selected e).datum := (selected e).receipts.2.2.2.2
  have native (e : Fin q) : SelectedBoundedPreparedRepliesInReservedClasses
      (selected e).datum (selected e).supply V.mark :=
    (selected e).selectedReplies (negative e)
  obtain ⟨choice⟩ := nonempty_preparedSquareSheetSelection_of_selectedReplies services weight0 frames
    (fun e => (selected e).datum) (fun e => (selected e).supply) full
    (fun e Q {ι} B => (selected e).carries Q (ι := ι) B) native
  refine ⟨choice, fun words => ?_⟩
  rw [choice.mark, choice.power]
  exact nativeWindowEquationSelections_of_admittedPreparedReplies words (fun _ => 1) (fun _ => one_pos)
    (fun e => (selected e).datum) (fun e => (selected e).supply) full
    (fun e Q {ι} B => (selected e).carries Q (ι := ι) B) native

/-- The differentiated negative rate of each selected equation pays its
cleanup at the lead used by the bounded comparison.
Source: `04-calculus.tex:417–429,494–537,795–869`. -/
theorem exists_preparedSquareSheetSelection_of_negativeRate
    (services : ReserveDraft.PreparedRoomServices V near) {weight : ℝ} (weight0 : 0 ≤ weight)
    {depth : RayDepth V.chart}
    (frames : NativeWindowFrameClasses V.toWideChart V.mark V.order V.power depth)
    (selected : ∀ e, PreparedSquareEquationDatum S V e)
    (negative : ∀ e, NegativeRateBelowLastAfter (selected e).datum (selected e).supply V.mark) :
    ∃ choice : PreparedSquareSheetSelection (S := S) V weight,
      ∀ words, NativeWindowEquationSelections S V.toWideChart choice.sheets.old choice.sheets.power words :=
  exists_preparedSquareSheetSelection_of_negativeCore services weight0 frames selected
    (fun e => negativeCoreAskedAfter_of_rate (negative e))

/-- Select the marked square directly from the uniform negative-prefix
values of its original equations. -/
theorem exists_preparedSquareSheetSelection_of_uniformNegativeValues
    (services : ReserveDraft.PreparedRoomServices V near) {weight : ℝ} (weight0 : 0 ≤ weight)
    {depth : RayDepth V.chart}
    (frames : NativeWindowFrameClasses V.toWideChart V.mark V.order V.power depth)
    (selected : ∀ e, PreparedSquareEquationDatum S V e) (hm : 0 < m)
    (values : ∀ e, UniformNegativePrefixValues hm (selected e).datum (selected e).supply V.mark) :
    ∃ choice : PreparedSquareSheetSelection (S := S) V weight,
      ∀ words, NativeWindowEquationSelections S V.toWideChart choice.sheets.old choice.sheets.power words :=
  exists_preparedSquareSheetSelection_of_negativeCore services weight0 frames selected
    (fun e => (values e).negativeCoreAskedAfter)

#print axioms PreparedSquareEquationDatum.selectedReplies
#print axioms exists_preparedSquareSheetSelection_of_negativeRate
#print axioms exists_preparedSquareSheetSelection_of_uniformNegativeValues

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
