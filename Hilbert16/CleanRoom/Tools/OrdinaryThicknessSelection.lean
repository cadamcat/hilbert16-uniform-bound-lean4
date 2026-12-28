import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedPrefix
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonModerate
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonInterior
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrespondingSites
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FamilyGeneratorBounds
import Hilbert16.CleanRoom.FinalCharges
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.GeneratedCharges
import Hilbert16.CleanRoom.GeneratedSteps
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.IntervalCalls
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedEstimates
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.MatchesThrough
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryJetsValue
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixProfiles
import Hilbert16.CleanRoom.PrefixTests
import Hilbert16.CleanRoom.PromotionResponse
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedMatches
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.SelectedSites
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.SelectionFree
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.ThicknessResult
import Hilbert16.CleanRoom.ThroughFloors
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.HistoryKeepsSlices
import Hilbert16.CleanRoom.Tools.OrdinaryReplayReceipt
import Hilbert16.CleanRoom.TrackedRegime
/-! # The common family member after its last selection

Retain the ordinary input comparison from the actual completed replay. In a
thickness substitution the record and exogenous entries are
the actual lifted entries of the center in their original order.
The retained free inputs agree even at an uncalibrated point.
Source: `05-elimination.tex:233–245,319–352,383–435,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order B budget prec : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {old : Powers}

set_option maxHeartbeats 3200000 in
theorem assignedPrefix.thickness_selection_with_receipt (calculus : Packages.FormulaPacketClosure source)
    (thick : R.mode.fresh = 1) (moderate : R.Moderate old order)
    (done : R.assignedPrefix (liftRadius old) B order prec C.changes.length budget)
    (paid : requiredBudget old order (liftRadius old) 1 prec ≤ budget) (accuracy : ℕ)
    (ordinaryPaid : accuracy + 1 ≤ budget) :
    let w := R.ambientReferenceTransverse
    let pw := liftRadius old
    let out := outputPowers old order pw 1
    Reached source fun Z =>
      ∃ (V : Segment X I Z) (M : Layout V e r),
        R.keeps M ∧ M.records = R.liftSlots L.records ∧ M.exogenous = R.liftSlots L.exogenous ∧
        (∀ᶠ i in atTop, ∀ j, V.atStart (Z.anchors.point i) (Fin.natAdd I.n (V.retention.free j)) =
          X.anchors.point (V.index i) (Fin.natAdd X.n j)) ∧
        R.Comparisons V w (fun _ => pw) (fun _ => pw) order prec ∧
        R.Tubes V w (fun _ => pw) (fun _ => pw) order prec ∧
        R.argumentComparisons V w (fun _ => pw) order prec ∧
        (∀ i c, V.changes[i]? = some c → V.validChange i c) ∧
        V.StoredStart ∧ R.generated Z ∧ R.orderedThrough V C.changes.length ∧ R.hitCharges V ∧
        (∀ a, V.equations (V.shape.length - C.shape.length + a) =
          (C.equations a).map (GermTuple.front R.mode.baseValue)) ∧
        (∀ a, AnalyticSite.corresponds R.mode.baseValue (J.replayProfiles R.mode.baseValue C.shape a)
          (C.sites a) (V.sites (V.shape.length - C.shape.length + a))) ∧
        R.lowerRecords M w pw pw prec ∧
        M.Bounds (V.hitScale w) order out none ∧ R.correction M w old out 0 prec ∧
        R.OrdinaryReplayReceipt V accuracy ∧ V.ReadsRoom ∧
        (X.history.chain.cutsKeepSlices → I.history.chain.cutsKeepSlices → Z.history.chain.cutsKeepSlices) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, H, V, O, dim, time, slot, offset, depth,
    lift, matched, tests, current⟩ := done
  rw [C.stage_last] at current
  obtain ⟨oldPath, after, p, proj, values⟩ := current
  have prior := (values.ordinary 0 (accuracy+1) (by omega)).inputs calculus values.equation
  have test := values.row.test_inputs values.power
  obtain ⟨trackClock, track⟩ := test.2.2.2.2.2.2
  have admitted := test.admitted
  obtain ⟨reads, stored, valid, ordered, paired, init, start, stable, equation, liftRoom, liftSlices⟩ := lift
  have row := values.row.boundary (V := V) ordered.1 ordered.2.1
  cases mode : R.mode with
  | promotion => rw [mode] at thick; cases thick
  | thickness a u floor =>
    rw [openingEquation, mode] at equation
    have earlier : L.Bounds (R.ambientReferenceTransverse ∘ R.referenceIndex)
        (max order 2 + 1) old none := by
      rw [show R.ambientReferenceTransverse ∘ R.referenceIndex = R.referenceTransverse from
        funext R.ambientReferenceTransverse_at]
      exact moderate.2.1
    have unit : ∀ᶠ i in atTop, 0 < R.ambientReferenceTransverse (R.referenceIndex i) ∧
        R.ambientReferenceTransverse (R.referenceIndex i) ≤ 1 := by
      simp only [ambientReferenceTransverse_at]
      exact (R.reference_scale calculus).1
    have scale : ∀ i, R.referenceTransverse i = R.ambientReferenceTransverse (R.referenceIndex i) ^ 1 :=
      fun i => by rw [ambientReferenceTransverse_at, pow_one]
    obtain ⟨T', m', k', n', d', F', b', Y', B', H', W, M, tail, keep, records, extra, selected,
      compare, tubes, admissible, saves, lower, control, correction⟩ :=
      thickness_result calculus mode moderate.1 earlier unit scale
        (promotionThreshold_pays old order prec).2.1 (fun _ => reads) valid stored
        init (dim := dim) ⟨start, stable, equation⟩ ordered paired row paid 0
    have eqs := selected.equations init tail matched tests thick
    have sites := selected.corresponds init tail matched thick
    rw [mode] at eqs sites
    refine ⟨T', m', k', n', d', F', b', Y', B', H', W, M, keep, records, extra,
      selected.original_free moderate.1.1 start tail row, compare, tubes,
      selected.arguments_of_rooms (W.site_rooms_of_calculus calculus) init tail matched tests values.mono values.assigned.1,
      admissible, saves, selected.generated values.generated, selected.2.1,
      fun _ h => selected.charge start tail values.inside h,
      eqs, sites, lower, control, correction, ?_,
      liftRoom.later tail (selected.2.1.1.trans ordered.1.symm) (Segment.uncut_of_final selected.1),
      fun hX hI => tail.cutsKeepSlices_uncut (liftSlices hX hI) (Segment.uncut_of_final selected.1)⟩
    refine ⟨H.endpoint,V,O,tail,p,proj,time,_,ordered.1,selected.2.1.1,reads,values.equation,
      row.2.2.2.2.2.1,⟨trackClock,track⟩,admitted,prior,selected⟩

#print axioms assignedPrefix.thickness_selection_with_receipt

end Hilbert16.CleanRoom.LiftRequest
