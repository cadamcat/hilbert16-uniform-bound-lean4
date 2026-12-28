import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.CalibratedPowers
import Hilbert16.CleanRoom.CalibrationOrders
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.ConditionedPromotion
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectionPowers
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PlacedComparisons
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StartFree
import Hilbert16.CleanRoom.StoredStart
/-! # The common comparisons in both calibration cases of a promotion

The initial inverse estimate supplies the same output powers when
there is no correction to perform. A failure at the threshold also
excludes every requested higher calibration order.
Source: `05-elimination.tex:233–252,352–400,847–864,1009–1012`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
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

theorem lowerRecords_promotion (mode : R.mode = .promotion d a q ξ)
    (M : Layout V e' r') (w : ℕ → ℝ) (power loss accuracy : ℕ) :
    R.lowerRecords M w power loss accuracy := by
  intro fresh
  rw [mode] at fresh
  cases fresh

theorem correction_of_no_calibration (calculus : Packages.FormulaPacketClosure source)
    (inactive : ¬ (R.Calibrated ∧ R.CalibratedAt threshold))
    (M : Layout V e' r') (w : ℕ → ℝ) (old out : Powers) (precision : ℕ) :
    R.correction M w old out threshold precision := by
  intro cal
  refine ⟨fun h => (inactive ⟨cal, h⟩).elim, ?_⟩
  intro j _ hj
  exact (inactive ⟨cal, CalibratedAt.lower calculus hj (Nat.le_add_right _ _)⟩).elim

set_option maxHeartbeats 2500000 in
theorem promotion_comparisons (calculus : Packages.FormulaPacketClosure source)
    (mode : R.mode = .promotion d a q ξ) (layout : R.keepsAt M time)
    (regular : L.Regular)
    (earlier : L.Bounds (R.ambientReferenceTransverse ∘ R.referenceIndex) oldOrder old none)
    (reads : R.Calibrated → R.CalibratedAt threshold → V.InitialReadings)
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
    Reached source fun Z =>
      ∃ (B : Segment X I Z) (N : Layout B e' r'),
        E.Earlier Z ∧ R.keeps N ∧ N.records = M.records ∧ N.exogenous = M.exogenous ∧
        R.finalSelection V B O w pw ∧
        R.Comparisons B w (fun _ => pw) (fun _ => pw) order precision ∧
        R.Tubes B w (fun _ => pw) (fun _ => pw) order precision ∧
        (∀ i c, B.changes[i]? = some c → B.validChange i c) ∧
        B.StoredStart ∧ R.lowerRecords N w pw pw precision ∧
        N.Bounds (B.hitScale w) order out none ∧ R.correction N w old out threshold precision := by
  by_cases active : R.Calibrated ∧ R.CalibratedAt threshold
  · obtain ⟨s, B', H', S, M', _, _, _, _, _, _, records, extra, kept, reg, later, correction,
      remains, selected, compare, tubes⟩ := conditioned_promotion calculus mode active.1 active.2 layout
      regular earlier (reads active.1 active.2) valid stored one bounds le reserve equation
      init start ordered paired stable row floor depth
    apply H'.endpoint.reached
    exact ⟨V.extend S, M', S.earlier, ⟨time ∘ s, kept⟩, records, extra, selected, compare, tubes,
      reg.2.2.1, remains, lowerRecords_promotion mode _ _ _ _ _, later, correction⟩
  · have low := comparisonPower.precision old initial (Layout.correctionPowers order pw initial)
      pw (le_refl precision)
    have last := row.inputs (by omega : order + precision ≤ budget)
    obtain ⟨compare, tubes⟩ := paired.finish.at_endpoint ordered.finish last init hk start stable
    have aligned := row.final_anchor
    obtain ⟨retain, clock, _, index, _, _, _, lim, unit, _⟩ := row
    have center : ∀ᶠ i in atTop, M.assemble i (M.anchor i) = E.anchors.point i := by
      filter_upwards [aligned] with i hi
      exact M.assemble_anchor_of_free i
        (R.start_free_of_tracking V retain clock regular.1 p i (time i) (index i) hi)
    apply E.reached
    exact ⟨V, M, Or.inl rfl, ⟨time, layout⟩, rfl, rfl,
      finalSelection.self ordered hk stable, compare, tubes, valid, stored,
      lowerRecords_promotion mode _ _ _ _ _, bounds.before_correction one center lim unit order pw le,
      correction_of_no_calibration calculus active M _ _ _ _⟩

#print axioms lowerRecords_promotion
#print axioms correction_of_no_calibration
#print axioms promotion_comparisons

end Hilbert16.CleanRoom.LiftRequest
