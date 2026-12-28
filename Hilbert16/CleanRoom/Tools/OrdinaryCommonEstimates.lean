import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AssignedPrefix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonCorrection
import Hilbert16.CleanRoom.CommonEnd
import Hilbert16.CleanRoom.CommonEstimates
import Hilbert16.CleanRoom.CommonModerate
import Hilbert16.CleanRoom.CommonOperands
import Hilbert16.CleanRoom.CommonPositions
import Hilbert16.CleanRoom.CommonSelection
import Hilbert16.CleanRoom.CommonTubes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrespondingSites
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FamilyGeneratorBounds
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.GeneratedSteps
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InitialEquations
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixProfiles
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedSites
import Hilbert16.CleanRoom.SmallerScale
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessResult
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.OrdinaryReplayReceipt
import Hilbert16.CleanRoom.Tools.OrdinaryThicknessSelection
/-! # The estimates on the selected common domain

Fix the base exponents before the member and the accuracy.
Carry all field comparisons, including those on trial tubes,
to the common width at the same actual hit. At calibration,
use the final inverse estimates of the common profile.
Source: `05-elimination.tex:319–352,383–435,439–493,528–573,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order B budget acc prec : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {fixed : PrefixData J}

set_option maxHeartbeats 3200000 in
theorem assignedPrefix.common_estimates_with_receipt (calculus : Packages.FormulaPacketClosure source)
    (thick : R.mode.fresh = 1) (regular : L.Regular)
    (controlled : L.Controlled fixed R.centerClockWidth (max order 2 + 1) none)
    (target : Powers) (high : commonPrecision target acc ≤ prec)
    (done : R.assignedPrefix (liftRadius (fixed.powers fixed.shape.length).smallerScale)
      B order prec C.changes.length budget)
    (paid : requiredBudget (fixed.powers fixed.shape.length).smallerScale order
      (liftRadius (fixed.powers fixed.shape.length).smallerScale) 1 prec ≤ budget)
    (ordinaryAccuracy : ℕ) (ordinaryPaid : ordinaryAccuracy+1 ≤ budget) :
    let center := fixed.powers fixed.shape.length
    let out := outputPowers center.smallerScale order (liftRadius center.smallerScale) 1
    let w := R.ambientReferenceWidth
    let pw := R.mode.power * liftRadius center.smallerScale
    Reached source fun Z =>
      ∃ (V : Segment X I Z) (M : Layout V e r),
        R.keeps M ∧ M.records = R.liftSlots L.records ∧ M.exogenous = R.liftSlots L.exogenous ∧
        (∀ᶠ i in atTop, ∀ j, V.atStart (Z.anchors.point i) (Fin.natAdd I.n (V.retention.free j)) =
          X.anchors.point (V.index i) (Fin.natAdd X.n j)) ∧
        R.Comparisons V w (fun _ => pw) (fun _ => pw) order acc ∧
        R.Tubes V w (fun _ => pw) (fun _ => pw) order acc ∧
        R.argumentComparisons V w (fun _ => pw) order acc ∧
        (∀ i c, V.changes[i]? = some c → V.validChange i c) ∧
        V.StoredStart ∧ R.generated Z ∧ R.orderedThrough V C.changes.length ∧ R.hitCharges V ∧
        (∀ a, V.equations a = thicknessEquations R.mode fixed.equations a) ∧
        (∀ a, AnalyticSite.signatures (V.sites (V.shape.length - C.shape.length + a))
          (replayArguments R.mode.baseValue fixed a)) ∧
        R.lowerRecords M w pw pw acc ∧
        RoomIn Z.anchors.point (V.hitScale w) (R.mode.power * out.availableSource)
          (frozenSlice V.oldFree Z.anchors.point) Z.field.core.realDomain ∧
        M.JacobianBound id M.anchor (V.hitScale w) (R.mode.power * out.inverseJacobian) ∧
        (M.Bounds (V.hitScale w) order target none → R.correction M w center target 0 acc) ∧
        R.OrdinaryReplayReceipt V ordinaryAccuracy ∧ V.ReadsRoom ∧
        (X.history.chain.cutsKeepSlices → I.history.chain.cutsKeepSlices → Z.history.chain.cutsKeepSlices) := by
  have moderate := R.moderate_of_controlled calculus regular controlled
  obtain ⟨T', m', k', n', d', F', b', Y', B', H, V, M, keep, records, extra, free,
    compare, tubes, args, valid, stored, made, ordered, charges, eqs, sites, lower, bounds, correct, ordinary,
    liftRoom, liftSlices⟩ :=
    done.thickness_selection_with_receipt calculus thick moderate paid ordinaryAccuracy ordinaryPaid
  obtain ⟨room, jac⟩ := keep.common_end calculus free bounds
  unfold commonPrecision at high
  have le : acc ≤ prec := by omega
  have agree := controlled.2.1.1
  have tuples (a : ℕ) : AnalyticSite.signatures (V.sites (V.shape.length - C.shape.length + a))
      (replayArguments R.mode.baseValue fixed a) := by
    rw [replayArguments, ← agree.1]
    exact (sites a).signatures (agree.2.2.1 a)
  exact ⟨T', m', k', n', d', F', b', Y', B', H, V, M, keep, records, extra, free,
    compare.in_width calculus keep le, tubes.in_width calculus keep le,
    args.in_width calculus keep le, valid, stored, made, ordered, charges,
    ordered.all_equations thick valid eqs agree, tuples,
    lower.in_width calculus keep le, room, jac,
    (fun final => correct.common_width calculus thick final (by omega) (by omega) le),ordinary,liftRoom, liftSlices⟩

#print axioms assignedPrefix.common_estimates_with_receipt

end Hilbert16.CleanRoom.LiftRequest
