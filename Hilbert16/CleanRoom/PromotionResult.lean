import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InitialPowers
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotedComparisons
import Hilbert16.CleanRoom.PromotedResponseAtAnchor
import Hilbert16.CleanRoom.PromotionDirect
import Hilbert16.CleanRoom.PromotionJacobian
import Hilbert16.CleanRoom.PromotionLayout
import Hilbert16.CleanRoom.PromotionResponse
import Hilbert16.CleanRoom.PromotionSlots
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StartFree
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.TrackedRegime
/-! # Conditioning a completed promotion with its direct logarithmic derivative

The available radius and loss are fixed by the old powers. The
request beyond the threshold pays for the actual inverse-record
column. Higher calibration accuracies pay only for the corresponding
higher corrections.
Source: `05-elimination.tex:233–252,334–400,847–864,1009–1012`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order member cnt budget precision : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O : Endpoint source}
  {C : Segment Y J D} {L : Layout C (e + 1) r} {R : LiftRequest X I L}
  {V : Segment X I E} {proj : CommonInputs J I 1} {p : CommonInputs D E R.mode.fresh}
  {time : ℕ → ℕ} {γ : Fin cnt → Space D.m} {ξ : Fin (e + 1)} {old : Powers}
  {d l : ℕ} {a : Space l} {q : Promotion l I.m I.k} {hk : I.k = O.k}

set_option maxHeartbeats 3000000 in
theorem promotion_result (calculus : Packages.FormulaPacketClosure source)
    (mode : R.mode = .promotion d a q ξ)
    (moderate : R.Moderate old order)
    (schur : R.SchurAt old (max order 2 + 1) member)
    (chosen : promotionThreshold old order ≤ member)
    (reads : R.Calibrated → R.CalibratedAt (promotionThreshold old order) → V.InitialReadings)
    (valid : ∀ j c, V.changes[j]? = some c → V.validChange j c)
    (stored : V.StoredStart) (eq : R.PromotionEquation V.earlier q.sign)
    (init : I.Earlier O) (start : O.Earlier E)
    (ordered : R.orderedThrough V C.changes.length)
    (paired : R.pairedThrough V O R.ambientReferenceTransverse (liftRadius old)
      order precision C.changes.length)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free j))
      (V.hitScale R.ambientReferenceTransverse) (liftRadius old))
    (row : R.compared V C.earlier (Or.inl rfl : D.Earlier D) p proj time
      R.ambientReferenceTransverse (liftRadius old) budget γ)
    (depth : promotionBudget old order precision ≤ budget) :
    let w := R.ambientReferenceTransverse
    let pw := liftRadius old
    Reached source fun Z =>
      ∃ (B : Segment X I Z) (N : Layout B e (r + 1)),
        E.Earlier Z ∧ R.keeps N ∧ N.records = R.promotionRecords ξ ∧
        N.exogenous = R.promotionExtras ξ ∧
        R.finalSelection V B O w pw ∧
        R.Comparisons B w (fun _ => pw) (fun _ => pw) order precision ∧
        R.Tubes B w (fun _ => pw) (fun _ => pw) order precision ∧
        (∀ i c, B.changes[i]? = some c → B.validChange i c) ∧
        B.StoredStart ∧ R.lowerRecords N w pw pw precision ∧
        N.Bounds (B.hitScale w) order (promotionOutput old order) none ∧
        R.correction N w old (promotionOutput old order) (promotionThreshold old order) precision := by
  obtain ⟨_, _, enough, floor, first, last⟩ := promotionThreshold_pays old order precision
  have direct := promotion_direct mode V
  have aligned := row.final_anchor
  have data := row
  obtain ⟨retain, clock, strict, index, keep, _, _, lim, units, slots, _⟩ := data
  obtain ⟨_, _, _, room, _⟩ := slots
  obtain ⟨regular, bounds, _⟩ := moderate
  let M := promotionLayout mode keep stored.last ordered.finish
  have layout : R.keepsAt M time := promotionLayout_keeps mode keep stored.last ordered.finish strict index
  have response := row.promotion_response (M := M) calculus eq regular.1 (by omega) direct
  have jac := row.promotion_jacobian_of_response (M := M) (order := order) calculus mode rfl rfl regular.1
    bounds schur (enough.trans_le chosen) (first.trans depth) (by norm_num : (0 : ℝ) ≤ 4) response
  have center : ∀ᶠ i in atTop, M.assemble i (M.anchor i) = E.anchors.point i := by
    filter_upwards [aligned] with i hi
    exact M.assemble_anchor_of_free i (R.start_free_of_tracking V retain clock regular.1 p i (time i) (index i) hi)
  have initial := jac.comparison center room lim units (max order 1)
  have earlier : L.Bounds (R.ambientReferenceTransverse ∘ R.referenceIndex) (max order 2 + 1) old none := by
    rw [show R.ambientReferenceTransverse ∘ R.referenceIndex = R.referenceTransverse from
      funext R.ambientReferenceTransverse_at]
    exact bounds
  exact promotion_comparisons calculus mode layout regular earlier reads valid stored (le_max_right _ _)
    initial Layout.comparisonPowers_source.le Layout.comparisonPowers_image (PromotionEquation.at_anchors (V := V) eq)
    init start ordered paired stable row floor (last.trans depth)

#print axioms promotion_result

end Hilbert16.CleanRoom.LiftRequest
