import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.CalibratedPowers
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.ComparisonThin
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectedComparisons
import Hilbert16.CleanRoom.CorrectionPowers
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PlacedComparisons
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StartFree
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.ThicknessEquation
/-! # A common set of width powers for a thickness comparison

Use the same inverse powers whether or not the request is calibrated.
In the calibrated case the selected correction gives an exact hit.
In the other case the independent endpoint already has the required
bounds, and its earlier comparison points are its own images.
Source: `05-elimination.tex:233–252,319–352,383–400,425–435,653–673`. -/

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
  {V : Segment X I E} {M : Layout V e' r'} {time : ℕ → ℕ} {w : ℕ → ℝ}
  {initial old : Powers} {p : CommonInputs D E R.mode.fresh} {proj : CommonInputs J I 1}
  {γ : Fin cnt → Space D.m} {hk : I.k = O.k}

set_option maxHeartbeats 2500000 in
theorem thickness_comparisons (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {u : Space 1} {a : Space l} {t : ThicknessFloor d l I.m I.k}
    (mode : R.mode = .thickness a u t) (layout : R.keepsAt M time)
    (centerRegular : L.Regular) (earlier : L.Bounds (w ∘ R.referenceIndex) oldOrder old none)
    (reads : R.Calibrated → V.InitialReadings)
    (valid : ∀ j c, V.changes[j]? = some c → V.validChange j c)
    (stored : V.StoredStart) (one : 1 ≤ initialOrder)
    (bounds : M.Bounds (V.hitScale w) initialOrder initial none)
    (lower : R.lowerRecords M w pw pw precision)
    (le : initial.availableSource ≤ pw) (reserve : initial.inverseSource + initial.inverseJacobian ≤ initial.image)
    (init : I.Earlier O) (thin : R.thinAt hk V.earlier time (u 0) w pw)
    (ordered : R.orderedThrough V C.changes.length)
    (paired : R.pairedThrough V O w pw order precision C.changes.length)
    (row : R.compared V C.earlier (Or.inl rfl : D.Earlier D) p proj time w pw budget γ)
    (depth : order + (comparisonPower old initial
      (Layout.correctionPowers order pw initial) pw precision + 1) ≤ budget) :
    Reached source fun Z =>
      ∃ (B : Segment X I Z) (N : Layout B e' r'),
        E.Earlier Z ∧ R.keeps N ∧ N.records = M.records ∧ N.exogenous = M.exogenous ∧
        R.finalSelection V B O w pw ∧
        R.Comparisons B w (fun _ => pw) (fun _ => pw) order precision ∧
        R.Tubes B w (fun _ => pw) (fun _ => pw) order precision ∧
        (∀ i c, B.changes[i]? = some c → B.validChange i c) ∧
        B.StoredStart ∧ R.lowerRecords N w pw pw precision ∧
        N.Bounds (B.hitScale w) order (Layout.correctionPowers order pw initial) none ∧
        R.correction N w old (Layout.correctionPowers order pw initial) threshold precision := by
  obtain ⟨start, stable, fresh, equation⟩ := thin
  have retain := ordered.1
  rw [← retain] at stable
  by_cases cal : R.Calibrated
  · obtain ⟨out, pinned, _, _, correct⟩ :=
      corrected_comparisons (X := X) calculus order pw initial le reserve
    subst out
    obtain ⟨s, B', H', S, M', hs, plain, ch, idx, inp, perm, records, extra,
      kept, regular, later, correction, transfer, remains, selected, compare, tubes⟩ :=
      correct R M (threshold := threshold) p w proj γ hk mode cal layout centerRegular
        earlier (reads cal) valid stored one bounds equation init start ordered paired stable row depth
    apply H'.endpoint.reached
    exact ⟨V.extend S, M', S.earlier, ⟨time ∘ s, kept⟩, records, extra, selected, compare, tubes,
      regular.2.2.1, remains, transfer lower, later, correction⟩
  · have low := comparisonPower.precision old initial (Layout.correctionPowers order pw initial)
      pw (le_refl precision)
    have last := row.inputs (by omega : order + precision ≤ budget)
    obtain ⟨compare, tubes⟩ := paired.finish.at_endpoint ordered.finish last init hk start stable
    have aligned := row.final_anchor
    obtain ⟨_, clock, _, index, _, _, _, lim, unit, _⟩ := row
    have center : ∀ᶠ i in atTop, M.assemble i (M.anchor i) = E.anchors.point i := by
      filter_upwards [aligned] with i hi
      exact M.assemble_anchor_of_free i
        (R.start_free_of_tracking V retain clock centerRegular.1 p i (time i) (index i) hi)
    apply E.reached
    exact ⟨V, M, Or.inl rfl, ⟨time, layout⟩, rfl, rfl,
      finalSelection.self ordered hk stable, compare, tubes, valid, stored, lower,
      bounds.before_correction one center lim unit order pw le, fun h => (cal h).elim⟩

#print axioms thickness_comparisons

end Hilbert16.CleanRoom.LiftRequest
