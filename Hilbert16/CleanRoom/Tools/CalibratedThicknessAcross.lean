import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.CalibratedPowers
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.ChronologicalOpening
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.ComparisonThin
import Hilbert16.CleanRoom.ConditionedThickness
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectionPowers
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InitialPowers
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerComparison
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.ThicknessInitial
import Hilbert16.CleanRoom.ThicknessPermutation
import Hilbert16.CleanRoom.ThicknessResult
import Hilbert16.CleanRoom.Tools.ComparisonsAcross
import Hilbert16.CleanRoom.Tools.FinalComparisonAcross
import Hilbert16.CleanRoom.Tools.FullFreezeComparison
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.PairedPrefix
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
/-! # The selected comparisons of the calibrated thickness lift

The full freeze gives the estimates used to select the corrected member.
The selection preserves the independent comparisons on the chosen slice,
including the last comparison on the chart of the corrected member.
Source: `05-elimination.tex:319–352,383–400,425–435,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order oldOrder budget pw cnt exponent precision lF : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {p : CommonInputs D E R.mode.fresh} {time : ℕ → ℕ} {ρ : ℕ → ℝ}
  {proj : CommonInputs J I 1} {γ : Fin cnt → Space D.m} {old : Powers}
  {dim : I.k = O.k} {fr : Fin lF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 3200000 in
theorem calibrated_thickness_result_sel_with_selection (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {u : Space 1} {a : Space l} {floor : ThicknessFloor d l I.m I.k}
    (mode : R.mode = .thickness a u floor) (calibrated : R.Calibrated) (regular : L.Regular)
    (earlier : L.Bounds (ρ ∘ R.referenceIndex) oldOrder old none)
    (unit : ∀ᶠ i in atTop, 0 < ρ (R.referenceIndex i) ∧ ρ (R.referenceIndex i) ≤ 1)
    (scale : ∀ i, R.referenceTransverse i = ρ (R.referenceIndex i) ^ exponent)
    (room : old.inverseJacobian < pw) (reads : V.InitialReadings)
    (valid : ∀ j c, V.changes[j]? = some c → V.validChange j c) (stored : V.StoredStart)
    (start : O.Earlier E) (stable : O.StableThrough E
      (fun j => Fin.cast dim (V.retention.free (fr j))) (V.hitScale ρ) pw)
    {fresh : Fin E.n} (equation : R.ThicknessEquation V.earlier (u 0) time fresh)
    (ordered : R.orderedThrough V C.changes.length)
    (paired : R.pairedThroughSel fr V O ρ pw order precision C.changes.length)
    (row : R.comparedSel fr V C.earlier (Or.inl rfl : D.Earlier D) p proj time ρ pw budget γ)
    (depth : requiredBudget old order pw exponent precision ≤ budget) (threshold : ℕ) :
    Reached source fun Z =>
      ∃ (B : Segment X I Z) (N : Layout B e r),
        E.Earlier Z ∧ R.keeps N ∧ N.records = R.liftSlots L.records ∧
        N.exogenous = R.liftSlots L.exogenous ∧
        R.ComparisonsSel fr B ρ (fun _ => pw) (fun _ => pw) order precision ∧
        (∀ i c, B.changes[i]? = some c → B.validChange i c) ∧
        B.StoredStart ∧ R.lowerRecords N ρ pw pw precision ∧
        N.Bounds (B.hitScale ρ) order (outputPowers old order pw exponent) none ∧
        R.correction N ρ old (outputPowers old order pw exponent) threshold precision ∧
        R.finalSelection V B E ρ pw ∧
        O.StableThrough Z (fun j => Fin.cast dim (B.retention.free (fr j))) (B.hitScale ρ) pw := by
  have thick : R.mode.fresh = 1 := by rw [mode]; rfl
  obtain ⟨depth₀, depth₂⟩ := max_le_iff.mp depth
  obtain ⟨first, columns⟩ := max_le_iff.mp depth₀
  let initial := initialPowers old order pw exponent
  let out := outputPowers old order pw exponent
  let aim := comparisonPower old initial out pw precision + 1
  have fit : order + aim ≤ budget := depth₂
  have full := row.full_freeze
  have aligned := full.final_anchor
  have bits := row
  obtain ⟨retain, clock, _, _, pass, _, _, lim, units, slots, _⟩ := bits
  obtain ⟨_, _, _, selectedRoom, _, _⟩ := slots
  have thin : R.thinAt V.sameFree V.earlier time (u 0) ρ pw :=
    ⟨Or.inl rfl, Endpoint.StableThrough.refl _ (units.mono fun _ h => h.1), fresh, equation⟩
  obtain ⟨M, layout, perm, records, extra, bounds⟩ :=
    full.thickness_initial calculus thick stored ordered.finish thin regular.1 earlier unit scale first order
  have lower := full.lower_records thick perm
    (fun j => congrArg (fun g : Fin r ↪ Fin (I.n + I.k) => g j) records)
    regular.1 earlier room columns
  obtain ⟨out', pinned, _, _, correct⟩ := conditioned_thickness (X := X) calculus order pw initial
    (Layout.comparisonPowers_source.le) Layout.comparisonPowers_image
  subst out'
  obtain ⟨s, B', H', S, M', _, _, steps, _, inp, _, recs, exo, kept, good, later, correction, transfer, advance⟩ :=
    correct R M (threshold := threshold) p ρ mode calibrated layout regular.1 earlier retain clock
      reads ordered.finish.counts.2.1 valid (layout.count ordered.finish regular) stored.last
      (le_max_right _ _) bounds lim units equation pass aligned (full.inputs fit) (Nat.lt_succ_self _)
  have after : E.StableThrough H'.endpoint V.oldFree ((V.extend S).hitScale ρ) pw :=
    advance V.sameFree (Endpoint.StableThrough.refl _ (units.mono fun _ h => h.1))
  have stability : O.StableThrough H'.endpoint (fun j => Fin.cast dim (V.retention.free (fr j)))
      ((V.extend S).hitScale ρ) pw :=
    selected_stability_of_suffix dim stable after selectedRoom units
  have paid := comparisonPower.precision old initial out pw (le_refl precision)
  have last : R.inputsAtAnchorSel fr V D E ρ pw order precision := row.inputs (by
    change order + (comparisonPower old initial out pw precision + 1) ≤ budget at fit
    omega)
  have compare := (paired.select steps).finish (ordered.finish.select steps)
    (last.last dim start inp stability) dim stability
  apply H'.endpoint.reached
  exact ⟨V.extend S, M', S.earlier, ⟨time ∘ s, kept⟩, recs.trans records, exo.trans extra,
    compare, good.2.2.1, stored.extend S, transfer lower, later, correction,
    finalSelection.correct ordered steps V.sameFree after, stability⟩

set_option maxHeartbeats 3200000 in
theorem calibrated_thickness_result_sel (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {u : Space 1} {a : Space l} {floor : ThicknessFloor d l I.m I.k}
    (mode : R.mode = .thickness a u floor) (calibrated : R.Calibrated) (regular : L.Regular)
    (earlier : L.Bounds (ρ ∘ R.referenceIndex) oldOrder old none)
    (unit : ∀ᶠ i in atTop, 0 < ρ (R.referenceIndex i) ∧ ρ (R.referenceIndex i) ≤ 1)
    (scale : ∀ i, R.referenceTransverse i = ρ (R.referenceIndex i) ^ exponent)
    (room : old.inverseJacobian < pw) (reads : V.InitialReadings)
    (valid : ∀ j c, V.changes[j]? = some c → V.validChange j c) (stored : V.StoredStart)
    (start : O.Earlier E) (stable : O.StableThrough E
      (fun j => Fin.cast dim (V.retention.free (fr j))) (V.hitScale ρ) pw)
    {fresh : Fin E.n} (equation : R.ThicknessEquation V.earlier (u 0) time fresh)
    (ordered : R.orderedThrough V C.changes.length)
    (paired : R.pairedThroughSel fr V O ρ pw order precision C.changes.length)
    (row : R.comparedSel fr V C.earlier (Or.inl rfl : D.Earlier D) p proj time ρ pw budget γ)
    (depth : requiredBudget old order pw exponent precision ≤ budget) (threshold : ℕ) :
    Reached source fun Z =>
      ∃ (B : Segment X I Z) (N : Layout B e r),
        E.Earlier Z ∧ R.keeps N ∧ N.records = R.liftSlots L.records ∧
        N.exogenous = R.liftSlots L.exogenous ∧
        R.ComparisonsSel fr B ρ (fun _ => pw) (fun _ => pw) order precision ∧
        (∀ i c, B.changes[i]? = some c → B.validChange i c) ∧
        B.StoredStart ∧ R.lowerRecords N ρ pw pw precision ∧
        N.Bounds (B.hitScale ρ) order (outputPowers old order pw exponent) none ∧
        R.correction N ρ old (outputPowers old order pw exponent) threshold precision := by
  apply Reached.elim (calibrated_thickness_result_sel_with_selection calculus mode calibrated regular earlier
    unit scale room reads valid stored start stable equation ordered paired row depth threshold)
  rintro Z ⟨B,N,tail,keep,recs,exos,compare,admissible,saves,lower,control,correct,_,_⟩
  exact Z.reached _ ⟨B,N,tail,keep,recs,exos,compare,admissible,saves,lower,control,correct⟩

#print axioms calibrated_thickness_result_sel_with_selection
#print axioms calibrated_thickness_result_sel

end Hilbert16.CleanRoom.LiftRequest
