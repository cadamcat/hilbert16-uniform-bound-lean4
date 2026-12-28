import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientSquare
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.CalibratedPowers
import Hilbert16.CleanRoom.CalibrationOrders
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.ConditionedSelection
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectSquare
import Hilbert16.CleanRoom.CorrectedComparisons
import Hilbert16.CleanRoom.CorrectedPlacement
import Hilbert16.CleanRoom.CorrectionPowers
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PairedComparisons
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PhysicalCorrection
import Hilbert16.CleanRoom.PlacedComparisons
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotedAnchor
import Hilbert16.CleanRoom.PromotedError
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedEstimates
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StartFree
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
/-! # Exact correction of a calibrated promotion

At the largest applicable calibration order the discrepancy lies
inside the prescribed inverse ball. Use one fixed continuation for
all the lower orders. The earlier comparisons and the trial tubes
are then read on that same continuation.
Source: `05-elimination.tex:184–200,245–252,383–400,847–864,1009–1012`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' order pw cnt initialOrder oldOrder budget precision threshold : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'} {time : ℕ → ℕ}
  {initial old : Powers} {p : CommonInputs D E R.mode.fresh} {proj : CommonInputs J I 1}
  {γ : Fin cnt → Space D.m} {hk : I.k = O.k}
  {d l : ℕ} {a : Space l} {q : Promotion l I.m I.k} {ξ : Fin e}

set_option maxHeartbeats 3000000 in
theorem conditioned_promotion (calculus : Packages.FormulaPacketClosure source)
    (mode : R.mode = .promotion d a q ξ)
    (cal : R.Calibrated) (base : R.CalibratedAt threshold) (layout : R.keepsAt M time)
    (regular : L.Regular)
    (earlier : L.Bounds (R.ambientReferenceTransverse ∘ R.referenceIndex) oldOrder old none)
    (reads : V.InitialReadings)
    (valid : ∀ j c, V.changes[j]? = some c → V.validChange j c)
    (stored : V.StoredStart) (one : 1 ≤ initialOrder)
    (bounds : M.Bounds (V.hitScale R.ambientReferenceTransverse) initialOrder initial none)
    (le : initial.availableSource ≤ pw)
    (reserve : initial.inverseSource + initial.inverseJacobian ≤ initial.image)
    (equation : ∀ᶠ i in atTop, V.atStart (E.anchors.point i) R.augmented.transverseIndex =
        R.width.current I (V.atStart (E.anchors.point i)) ^ R.mode.power * lateralSign q.sign)
    (init : I.Earlier O) (start : O.Earlier E)
    (ordered : R.orderedThrough V C.changes.length)
    (paired : R.pairedThrough V O R.ambientReferenceTransverse pw order precision C.changes.length)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free j))
      (V.hitScale R.ambientReferenceTransverse) pw)
    (row : R.compared V C.earlier (Or.inl rfl : D.Earlier D) p proj time
      R.ambientReferenceTransverse pw budget γ)
    (floor : comparisonPower old initial (Layout.correctionPowers order pw initial) pw 0 < threshold)
    (depth : order + (comparisonPower old initial
      (Layout.correctionPowers order pw initial) pw precision + 1) ≤ budget) :
    let w := R.ambientReferenceTransverse
    let out := Layout.correctionPowers order pw initial
    ∃ (s : ℕ → ℕ) (B' : PacketRegimeWitness E.field.core) (H' : StageHistory source E.slots B')
      (S : Segment E E H'.endpoint) (M' : Layout (V.extend S) e' r'),
      StrictMono s ∧ (S.retention = Retention.identity E ∧ S.clock = id) ∧ S.changes = [.select, .adjust] ∧
      E.indexAt H'.endpoint S.earlier = s ∧ E.inputAt H'.endpoint S.earlier = id ∧
      M'.perm = M.perm ∧ M'.records = M.records ∧ M'.exogenous = M.exogenous ∧
      R.keepsAt M' (time ∘ s) ∧ M'.Regular ∧
      M'.Bounds ((V.extend S).hitScale w) order out none ∧
      R.correction M' w old out threshold precision ∧
      (V.extend S).StoredStart ∧
      R.finalSelection V (V.extend S) O w pw ∧
      R.Comparisons (V.extend S) w (fun _ => pw) (fun _ => pw) order precision ∧
      R.Tubes (V.extend S) w (fun _ => pw) (fun _ => pw) order precision := by
  let w := R.ambientReferenceTransverse
  obtain ⟨out, pinned, _, _, correct⟩ :=
    Layout.conditioned_selection (X := X) order pw initial le reserve
  subst out
  let out := Layout.correctionPowers order pw initial
  obtain ⟨j, hj, paid, maximal⟩ := CalibratedAt.largest base precision
  have enough : comparisonPower old initial out pw j < threshold + j :=
    lt_of_le_of_lt (comparisonPower.add _ _ _ _ _) (Nat.add_lt_add_right floor j)
  have cut := lt_of_le_of_lt (comparisonPower.mono old initial out pw hj)
    (Nat.lt_succ_self _)
  have low := comparisonPower.precision old initial out pw (le_refl precision)
  have last := row.inputs (by unfold out at low; omega : order + precision ≤ budget)
  have estimate := row.inputs depth
  have aligned := row.final_anchor
  obtain ⟨retain, clock, ht, index, keep, _, _, lim, unit, _⟩ := row
  have approx := layout.promotion_anchor mode p keep aligned
  have center : ∀ᶠ i in atTop, M.assemble i (M.anchor i) = E.anchors.point i := by
    filter_upwards [aligned] with i hi
    exact M.assemble_anchor_of_free i (R.start_free_of_tracking V retain clock regular.1 p i (time i) (index i) hi)
  have ambient := promotion_error calculus mode cal paid p keep ht.tendsto_atTop index aligned
    equation estimate cut enough
  have residual := R.square_error M regular.1 retain clock ht.tendsto_atTop index center ambient
  obtain ⟨s, B', H', S, M', K, hs, hK, plain, ch, idx, inp, perm, records, extra, square, output,
    hit, later, _, correction, advance⟩ :=
    correct M w (R.reference_extra M time) one stored.last center bounds lim unit
      (residual.lower (comparisonPower.source _ _ _ _ _) unit)
  have full := ordered.finish.counts.2.1
  have count := layout.count ordered.finish regular
  have reg := Segment.regular_after_selection M' reads ch full valid count hit later
  refine ⟨s, B', H', S, M', hs, plain, ch, idx, inp, perm, records, extra,
    layout.select hs idx perm records extra, reg, later, ?_, stored.extend S,
    finalSelection.correct ordered ch hk (advance hk stable),
    paired.finish.select ordered.finish last init hk start ch inp (advance hk stable)⟩
  intro _
  refine ⟨fun _ => reg, ?_⟩
  intro k hk paid'
  have up := maximal k hk paid'
  exact selected_estimates layout reg regular.1 p keep earlier later unit aligned center approx
    hs idx perm records extra square output
    (ambient.lower (comparisonPower.precision _ _ _ _ up) unit)
    (residual.lower (comparisonPower.image _ _ _ _ up) unit) hK correction

#print axioms conditioned_promotion

end Hilbert16.CleanRoom.LiftRequest
