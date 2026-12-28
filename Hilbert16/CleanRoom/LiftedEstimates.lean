import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalLayout
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PlacedComparisons
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotedComparisons
import Hilbert16.CleanRoom.PromotionResponse
import Hilbert16.CleanRoom.PromotionResult
import Hilbert16.CleanRoom.PromotionSlots
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.ThicknessResult
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
/-! # The estimates at the end of the paired list

All powers used in conditioning are fixed before the requested
accuracy. The center inverse is needed in the promotion case only
when the specified inverse-record estimate is available. The map
and tube comparisons hold also without that estimate.
Source: `05-elimination.tex:233–252,319–400,653–673,847–864`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r order member precision budget cnt : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {time : ℕ → ℕ} {dim : I.k = O.k}
  {γ : Fin cnt → Space D.m} {old : Powers}
  {p : CommonInputs D E R.mode.fresh} {proj : CommonInputs J I 1}

def liftBudget (old : Powers) (order precision : ℕ) :=
  max (order + precision) (max (requiredBudget old order (liftRadius old) 1 precision)
    (promotionBudget old order precision))

def liftPowers (R : LiftRequest X I L) (old : Powers) (order : ℕ) : Powers :=
  match R.mode with
  | .thickness .. => outputPowers old order (liftRadius old) 1
  | .promotion .. => promotionOutput old order

set_option maxHeartbeats 3000000 in
theorem lifted_estimates (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate old order)
    (done : R.liftedThrough V dim time R.ambientReferenceTransverse (liftRadius old)
      order precision C.changes.length)
    (row : R.compared V C.earlier (Or.inl rfl : D.Earlier D) p proj time
      R.ambientReferenceTransverse (liftRadius old) budget γ)
    (depth : liftBudget old order precision ≤ budget) (member : ℕ) :
    let w := R.ambientReferenceTransverse
    let pw := liftRadius old
    let out := R.liftPowers old order
    let threshold := promotionThreshold old order
    Reached source fun Z =>
      ∃ (B : Segment X I Z) (e' r' : ℕ) (N : Layout B e' r'),
        E.Earlier Z ∧ R.keeps N ∧
        R.finalSelection V B O w pw ∧
        R.Comparisons B w (fun _ => pw) (fun _ => pw) order precision ∧
        R.Tubes B w (fun _ => pw) (fun _ => pw) order precision ∧
        (∀ i c, B.changes[i]? = some c → B.validChange i c) ∧
        B.StoredStart ∧ R.lowerRecords N w pw pw precision ∧
        (R.mode.fresh = 1 ∨ (threshold ≤ member ∧ R.SchurAt old (max order 2 + 1) member) →
          N.Bounds (B.hitScale w) order out none ∧
          R.correction N w old out threshold precision) := by
  obtain ⟨le, other⟩ := max_le_iff.mp depth
  obtain ⟨thick, promote⟩ := max_le_iff.mp other
  obtain ⟨reads, stored, valid, ordered, paired, init, start, stable, equation, _⟩ := done
  cases mode : R.mode with
  | thickness a u floor =>
    rw [openingEquation, mode] at equation
    have same : R.ambientReferenceTransverse ∘ R.referenceIndex = R.referenceTransverse :=
      funext R.ambientReferenceTransverse_at
    have bounds : L.Bounds (R.ambientReferenceTransverse ∘ R.referenceIndex)
        (max order 2 + 1) old none := by rw [same]; exact moderate.2.1
    have unit : ∀ᶠ i in atTop, 0 < R.ambientReferenceTransverse (R.referenceIndex i) ∧
        R.ambientReferenceTransverse (R.referenceIndex i) ≤ 1 := by
      simp only [ambientReferenceTransverse_at]
      exact (R.reference_scale calculus).1
    have scale : ∀ i, R.referenceTransverse i = R.ambientReferenceTransverse (R.referenceIndex i) ^ 1 :=
      fun i => by rw [ambientReferenceTransverse_at, pow_one]
    obtain ⟨Z, mZ, kZ, nZ, dZ, FZ, bZ, YZ, BZ, G, B, N, before, keep, _, _,
        selected, comparisons, tubes, admissible, saves, lower, control, correction⟩ :=
      thickness_result calculus mode moderate.1 bounds unit scale
        (promotionThreshold_pays old order precision).2.1 (fun _ => reads) valid stored
        init (dim := dim) ⟨start, stable, equation⟩ ordered paired row thick (promotionThreshold old order)
    refine ⟨Z, mZ, kZ, nZ, dZ, FZ, bZ, YZ, BZ, G, B, _, _, N, before, keep,
      selected, comparisons, tubes, admissible, saves, lower, fun _ => ?_⟩
    rw [liftPowers, mode]
    exact ⟨control, correction⟩
  | promotion d a q ξ =>
    rw [openingEquation, mode] at equation
    rw [← row.1] at stable
    by_cases active : promotionThreshold old order ≤ member ∧ R.SchurAt old (max order 2 + 1) member
    · cases e with
      | zero => exact Fin.elim0 ξ
      | succ e =>
        obtain ⟨Z, mZ, kZ, nZ, dZ, FZ, bZ, YZ, BZ, G, B, N, before, keep, _, _,
          selected, comparisons, tubes, admissible, saves, lower, control, correction⟩ :=
          promotion_result calculus mode moderate active.2 active.1 (fun _ _ => reads)
            valid stored equation init start ordered paired stable row promote
        refine ⟨Z, mZ, kZ, nZ, dZ, FZ, bZ, YZ, BZ, G, B, _, _, N, before, keep,
          selected, comparisons, tubes, admissible, saves, lower, fun _ => ?_⟩
        rw [liftPowers, mode]
        exact ⟨control, correction⟩
    obtain ⟨comparisons, tubes⟩ := paired.finish.at_endpoint ordered.finish
      (row.inputs le) init dim start stable
    obtain ⟨e', r', N, layout⟩ := ordered.finish.layout row.2.2.2.2.1 stored.last
      row.2.2.1 row.2.2.2.1
    apply E.reached
    refine ⟨V, e', r', N, Or.inl rfl, ⟨time, layout⟩, finalSelection.self ordered dim stable,
      comparisons, tubes, valid, stored,
      lowerRecords_promotion mode _ _ _ _ _, ?_⟩
    rintro (fresh | yes)
    · cases fresh
    · exact (active yes).elim

#print axioms liftBudget
#print axioms liftPowers
#print axioms lifted_estimates

end Hilbert16.CleanRoom.LiftRequest
