import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.CalibratedPowers
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonOpening
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.ConditionedThickness
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectionPowers
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PairedComparisons
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessEquation
/-! # The common comparisons on an exactly corrected thickness lift

The input, trial and graph tests are transported through the very
continuation produced by the quantitative inverse. Its powers are
chosen before the member and the accuracy. The chronological order
and the stored ordinary readings survive selection and adjustment.
Source: `05-elimination.tex:319–332,383–400,425–435,528–573,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X : Endpoint source}

set_option maxHeartbeats 3000000 in
theorem corrected_comparisons (calculus : Packages.FormulaPacketClosure source)
    (order pw : ℕ) (initial : Powers)
    (le : initial.availableSource ≤ pw) (reserve : initial.inverseSource + initial.inverseJacobian ≤ initial.image) :
    ∃ out : Powers, out = Layout.correctionPowers order pw initial ∧ out.availableSource = pw ∧ pw < out.inverseSource ∧
    ∀ {I Y J D E O : Endpoint source} {e r e' r' : ℕ}
      {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)
      {V : Segment X I E} (M : Layout V e' r') {time : ℕ → ℕ}
      {d l : ℕ} {u : Space 1} {a : Space l} {t : ThicknessFloor d l I.m I.k}
      {old : Powers} {initialOrder oldOrder budget precision threshold cnt : ℕ}
      {fresh : Fin E.n} (p : CommonInputs D E R.mode.fresh) (w : ℕ → ℝ)
      (proj : CommonInputs J I 1) (γ : Fin cnt → Space D.m) (hk : I.k = O.k),
      R.mode = .thickness a u t → R.Calibrated → R.keepsAt M time →
      L.Regular → L.Bounds (w ∘ R.referenceIndex) oldOrder old none →
      V.InitialReadings → (∀ j c, V.changes[j]? = some c → V.validChange j c) →
      V.StoredStart → 1 ≤ initialOrder →
      M.Bounds (V.hitScale w) initialOrder initial none →
      R.ThicknessEquation V.earlier (u 0) time fresh →
      I.Earlier O → O.Earlier E →
      R.orderedThrough V C.changes.length →
      R.pairedThrough V O w pw order precision C.changes.length →
      O.StableThrough E (fun j => Fin.cast hk (V.retention.free j)) (V.hitScale w) pw →
      R.compared V C.earlier (Or.inl rfl : D.Earlier D) p proj time w pw budget γ →
      order + (comparisonPower old initial out pw precision + 1) ≤ budget →
      ∃ (s : ℕ → ℕ) (B' : PacketRegimeWitness E.field.core) (H' : StageHistory source E.slots B')
        (S : Segment E E H'.endpoint) (M' : Layout (V.extend S) e' r'),
        StrictMono s ∧ (S.retention = Retention.identity E ∧ S.clock = id) ∧ S.changes = [.select, .adjust] ∧
        E.indexAt H'.endpoint S.earlier = s ∧ E.inputAt H'.endpoint S.earlier = id ∧
        M'.perm = M.perm ∧ M'.records = M.records ∧ M'.exogenous = M.exogenous ∧
        R.keepsAt M' (time ∘ s) ∧ M'.Regular ∧
        M'.Bounds ((V.extend S).hitScale w) order out none ∧
        R.correction M' w old out threshold precision ∧
        (R.lowerRecords M w pw pw precision → R.lowerRecords M' w pw pw precision) ∧
        (V.extend S).StoredStart ∧
        R.finalSelection V (V.extend S) O w pw ∧
        R.Comparisons (V.extend S) w (fun _ => pw) (fun _ => pw) order precision ∧
        R.Tubes (V.extend S) w (fun _ => pw) (fun _ => pw) order precision := by
  obtain ⟨out, pinned, size, gap, correct⟩ :=
    conditioned_thickness (X := X) calculus order pw initial le reserve
  refine ⟨out, pinned, size, gap, ?_⟩
  intro I Y J D E O e r e' r' C L R V M time d l u a t old initialOrder oldOrder budget precision
    threshold cnt fresh p w proj γ hk mode cal layout centerRegular earlier reads valid stored one
    bounds equation init start ordered paired stable row depth
  have full := ordered.finish.counts.2.1
  have count := layout.count ordered.finish centerRegular
  have final := row.inputs depth
  have low := comparisonPower.precision old initial out pw (le_refl precision)
  have last := row.inputs (by omega : order + precision ≤ budget)
  have aligned := row.final_anchor
  obtain ⟨retain, clock, _, _, keep, _, _, lim, unit, _⟩ := row
  obtain ⟨s, B', H', S, M', hs, plain, ch, idx, inp, perm, records, extra,
    kept, regular, later, correction, lower, advance⟩ :=
    correct R M (threshold := threshold) (precision := precision) p w mode cal layout centerRegular.1
      earlier retain clock reads full valid count stored.last one bounds lim unit equation
      keep aligned final (Nat.lt_succ_self _)
  exact ⟨s, B', H', S, M', hs, plain, ch, idx, inp, perm, records, extra, kept, regular, later,
    correction, lower, stored.extend S,
    finalSelection.correct ordered ch hk (advance hk stable),
    paired.finish.select ordered.finish last init hk start ch inp
      (advance hk stable)⟩

#print axioms corrected_comparisons

end Hilbert16.CleanRoom.LiftRequest
