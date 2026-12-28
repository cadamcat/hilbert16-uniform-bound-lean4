import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedPrefix
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonSelection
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
import Hilbert16.CleanRoom.ReplaySites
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
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionOrdinaryReceipt
import Hilbert16.CleanRoom.TrackedRegime
/-! # The ordinary comparisons retained by the thickness selection

The common-domain construction compares the lower fields and inputs
on ordinary variations before correcting its final references. Keep
that actual preceding chart and its opening equation alongside the
corrected result. The subsequent selection and adjustment retain the
calculated fields. Source: `05-elimination.tex:439–493,891–909,943–950`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order B budget prec : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D Z : Endpoint source} {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {old : Powers}

/-- The selected lift has an actual preceding ordinary comparison
at the requested precision and its exact opening equation. -/
def ThicknessOrdinaryReadings (R : LiftRequest X I L) (W : Segment X I Z) (pw precision : ℕ) : Prop :=
  ∃ (E O : Endpoint source) (V : Segment X I E) (tail : E.Earlier Z)
    (time s : ℕ → ℕ) (p : CommonInputs D E R.mode.fresh) (proj : CommonInputs J I 1),
    R.finalSelection V W O R.ambientReferenceTransverse pw ∧ E.SameCalculatedFields Z ∧
    V.retention = R.retention ∧ V.InitialReadings ∧
    R.openingEquation V.earlier time ∧ p.retains ∧ (∀ i, (proj.ordinary i).val = i.val) ∧
    R.ordinaryInputs V.earlier C.earlier p proj precision ∧
    Tracks D.anchors.point D.b (p.project ∘ E.anchors.point) s ∧
    (∀ᶠ i in atTop, p.project (E.anchors.point i) ∈ D.field.core.realDomain) ∧
    ∃ τ : Fin (D.d+1) → Fin (E.d+1),
      ∀ i, R.OrdinaryComparison p precision (D.slots i).value (E.slots (τ i)).value

set_option maxHeartbeats 3200000 in
theorem assignedPrefix.thickness_selection_with_ordinary (calculus : Packages.FormulaPacketClosure source)
    (thick : R.mode.fresh = 1) (moderate : R.Moderate old order)
    (done : R.assignedPrefix (liftRadius old) B order prec C.changes.length budget)
    (paid : requiredBudget old order (liftRadius old) 1 prec ≤ budget)
    (precision : ℕ) (readable : readingBudget (liftRadius old) B (precision+1) ≤ budget) :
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
          R.ThicknessOrdinaryReadings V pw precision := by
  obtain ⟨_, _, _, _, _, _, _, _, _, H, V, O, dim, time, slot, offset, depth,
    lift, matched, tests, current⟩ := done
  rw [C.stage_last] at current
  obtain ⟨_, _, p, proj, values⟩ := current
  obtain ⟨reads, stored, valid, ordered, paired, init, start, stable, equation, _⟩ := lift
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
    obtain ⟨ordinary,τ,_,read⟩ := values.ordinary_values (V := V) calculus readable
    have testsInput := values.row.test_inputs values.power
    obtain ⟨s,track⟩ := testsInput.2.2.2.2.2.2
    have admit := testsInput.admitted
    have eqs := selected.equations init tail matched tests thick
    have sites := selected.corresponds init tail matched thick
    rw [mode] at eqs sites
    exact ⟨T', m', k', n', d', F', b', Y', B', H', W, M, keep, records, extra,
      selected.original_free moderate.1.1 start tail row, compare, tubes,
      selected.arguments_of_rooms (W.site_rooms_of_calculus calculus) init tail matched tests values.mono values.assigned.1,
      admissible, saves, selected.generated values.generated, selected.2.1,
      fun _ h => selected.charge start tail values.inside h,
      eqs, sites, lower, control, correction,
      _,O,V,tail,time,s,p,proj,selected,selected.sameCalculatedFields tail,ordered.1,reads,values.equation,
      values.row.2.2.1,values.row.2.2.2.1,ordinary,track,admit,τ,read⟩

#print axioms assignedPrefix.thickness_selection_with_ordinary

end Hilbert16.CleanRoom.LiftRequest
