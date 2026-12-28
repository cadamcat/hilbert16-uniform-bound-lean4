import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrespondingSites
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
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedEstimates
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixProfiles
import Hilbert16.CleanRoom.PromotionResponse
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.SelectionFree
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.ThicknessResult
import Hilbert16.CleanRoom.Tools.CalibratedThicknessAcross
import Hilbert16.CleanRoom.Tools.ComparisonsAcross
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.FullFreezeComparison
import Hilbert16.CleanRoom.Tools.HistoryKeepsSlices
import Hilbert16.CleanRoom.Tools.Sel.AllChanges
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedPrefix
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.MatchesThrough
import Hilbert16.CleanRoom.Tools.Sel.PairedPrefix
import Hilbert16.CleanRoom.Tools.Sel.PrefixTests
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.SelectedOrdinaryValues
import Hilbert16.CleanRoom.Tools.SelectedThicknessStructure
import Hilbert16.CleanRoom.Tools.ThicknessOrdinaryReadings
/-! # The structural data and readings of the selected thickness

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

set_option maxHeartbeats 3200000 in
theorem assignedPrefixSel.thickness_selection_with_ordinary (calculus : Packages.FormulaPacketClosure source)
    (thick : R.mode.fresh = 1) (calibrated : R.Calibrated) (moderate : R.Moderate old order)
    (done : R.assignedPrefixSel X.oldFree (liftRadius old) B order prec C.changes.length budget)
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
        R.ComparisonsSel X.oldFree V w (fun _ => pw) (fun _ => pw) order prec ∧
        (∀ i c, V.changes[i]? = some c → V.validChange i c) ∧
        V.StoredStart ∧ R.generated Z ∧ R.orderedThrough V C.changes.length ∧ R.hitCharges V ∧
        (∀ a, V.equations (V.shape.length - C.shape.length + a) =
          (C.equations a).map (GermTuple.front R.mode.baseValue)) ∧
        (∀ a, AnalyticSite.corresponds R.mode.baseValue (J.replayProfiles R.mode.baseValue C.shape a)
          (C.sites a) (V.sites (V.shape.length - C.shape.length + a))) ∧
        R.lowerRecords M w pw pw prec ∧
        M.Bounds (V.hitScale w) order out none ∧ R.correction M w old out 0 prec ∧
          R.ThicknessOrdinaryReadings V pw precision ∧ Z.history.chain.cutsKeepSlices := by
  obtain ⟨_, _, _, _, _, _, _, _, _, H, V, O, dim, time, slot, offset, depth,
    lift, matched, tests, current⟩ := done
  rw [C.stage_last] at current
  obtain ⟨_, _, p, proj, values⟩ := current
  obtain ⟨reads, stored, valid, ordered, paired, init, start, stable, equation, _, slices⟩ := lift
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
    obtain ⟨fresh, equation⟩ := equation
    have preserved : O.StableThrough H.endpoint (fun j => Fin.cast dim (V.retention.free (X.oldFree j)))
        (V.hitScale R.ambientReferenceTransverse) (liftRadius old) := by
      rw [ordered.1]
      exact @stable
    obtain ⟨T', m', k', n', d', F', b', Y', B', H', W, M, tail, keep, records, extra,
      compare, admissible, saves, lower, control, correction, selected, stability⟩ :=
      calibrated_thickness_result_sel_with_selection (dim := dim) calculus mode calibrated moderate.1 earlier unit scale
        (promotionThreshold_pays old order prec).2.1 reads valid stored start
        (fun {_} enter leave h => preserved enter leave h) equation ordered paired row paid 0
    obtain ⟨eqs, sites⟩ := selected.structure_on_slice init tail stability matched tests thick
    rw [mode] at eqs sites
    have read := values.thickness_ordinary_readings (V := V) tail selected ordered.1 reads calculus readable
    have cuts := tail.cutsKeepSlices_uncut slices (Segment.uncut_of_final selected.1)
    exact ⟨T', m', k', n', d', F', b', Y', B', H', W, M, keep, records, extra,
      selected.original_free moderate.1.1 (Or.inl rfl) tail row.full_freeze, compare,
      admissible, saves, selected.generated values.generated, selected.2.1,
      fun _ h => selected.charge (Or.inl rfl) tail values.inside.full_freeze h,
      eqs, sites, lower, control, correction, read, cuts⟩

#print axioms assignedPrefixSel.thickness_selection_with_ordinary


end Hilbert16.CleanRoom.LiftRequest
