import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.BoundedVisibleComposition
import Hilbert16.CleanRoom.Tools.CompletedChargeComposition
import Hilbert16.CleanRoom.Tools.CompletedLayoutAssembly
import Hilbert16.CleanRoom.Tools.LiteralSlots
import Hilbert16.CleanRoom.Tools.PrimitiveRowModels
import Hilbert16.CleanRoom.Tools.PrimitiveVisibleOutput
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RestrictionPlain
import Hilbert16.Retest.PrefixSupport
/-! # Visible composition without a new lower retest -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E D : Endpoint source}

namespace Retention

/-- The extra independent input count is exactly the excess of the
retained starting dimension. -/
theorem addedCount_size (p : Retention X I) : X.n + X.k + p.addedCount = I.n+I.k := by
  have size := Fintype.card_congr p.startOrder
  simp only [Fintype.card_fin] at size
  omega

end Retention

namespace Layout

variable {C : Segment X I E} {r e : ℕ}

theorem addedCount_eq (L : Layout C e r) : C.retention.addedCount = r+e := by
  let f : Fin (r+e) → {i // i ∉ range C.retention.position} :=
    fun j => ⟨L.referenceEmbedding j,(L.references _).mp ⟨j,rfl⟩⟩
  have inj : Function.Injective f := fun _ _ h => L.referenceEmbedding.injective (congrArg Subtype.val h)
  have surj : Function.Surjective f := by
    intro j
    obtain ⟨a,ha⟩ := (L.references j.val).mpr j.property
    exact ⟨a,Subtype.ext ha⟩
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm.trans (Fintype.card_fin _)

end Layout

namespace Change

variable {M K M' K' : ℕ}

theorem cast_promotion_count (cs : List (Change M K)) (m : M=M') (k : K=K') :
    ((cs.map (Change.cast m k)).filter (fun c => match c with | .promotion .. => true | _ => false)).length =
      (cs.filter (fun c => match c with | .promotion .. => true | _ => false)).length := by
  subst M' K'
  have eq : Change.cast (rfl : M=M) (rfl : K=K) = id := funext fun _ => rfl
  rw [eq,List.map_id]

theorem cast_mem_restrict (cs : List (Change M K)) (m : M=M') (k : K=K') (l : ℕ) :
    Change.restrict l ∈ cs.map (Change.cast m k) ↔ Change.restrict l ∈ cs := by
  subst M' K'
  have eq : Change.cast (rfl : M=M) (rfl : K=K) = id := funext fun _ => rfl
  rw [eq,List.map_id]

end Change

namespace Segment

variable (C : Segment X I E) (S : Segment E E D)

theorem extend_promotion_count : (C.extend S).promotionCount = C.promotionCount + S.promotionCount := by
  rw [← C.promotion_sum,← S.promotion_sum,← (C.extend S).promotion_sum]
  unfold shape
  rw [C.extend_changes,List.filterMap_append,List.map_append,List.sum_append]
  have cast {M K M' K' : ℕ} (cs : List (Change M K)) (m : M=M') (k : K=K') :
      (((cs.map (Change.cast m k)).filterMap Change.shape).map Shape.promotes).sum =
        ((cs.filterMap Change.shape).map Shape.promotes).sum := by
    subst M' K'
    have eq : Change.cast (rfl : M=M) (rfl : K=K) = id := funext fun _ => rfl
    rw [eq,List.map_id]
  rw [cast]

theorem extend_no_restriction (first : C.noRestriction) (second : S.noRestriction) : (C.extend S).noRestriction := by
  intro l mem
  rw [C.extend_changes,List.mem_append,Change.cast_mem_restrict] at mem
  exact mem.elim (first l) (second l)

theorem extend_active (active : 0 < C.shape.length) : 0 < (C.extend S).shape.length := by
  unfold shape at active ⊢
  rw [C.extend_changes,List.filterMap_append,List.length_append]
  omega

theorem extend_structural_index {s : ℕ} (le : s ≤ C.changes.length) : (C.extend S).structuralIndex s = C.structuralIndex s := by
  unfold structuralIndex
  rw [C.extend_changes,List.take_append_of_le_length le]

end Segment

namespace InductionCases

variable {X : Endpoint source} {i : Fin (X.d+1)} {p : ℕ} {δ : NumericalWidth}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- When the lower visible elimination starts directly on the
calibrated chart, its actual plain segment can be concatenated.
All monomial charges, the final room and inverse Jacobian then
come from the two given conditioning receipts. -/
theorem BoundedPrefix.visible_realization_compose_plain
    (B : BoundedPrefix X i p (.visible δ))
    (calculus : Packages.FormulaPacketClosure source)
    (positive : Visible δ (X.samples i)) (small : Tendsto (X.samples i) atTop (𝓝 0))
    {D : Endpoint source} (S : Segment B.E B.E D) (plain : S.Plain) {r : ℕ} (L : Layout S 0 r)
    (lower : L.Regular)
    (unit : D.UnitAt (S.outputSlot (B.segment.outputSlot i B.regular.1.slots) lower.1.slots))
    (control : ∀ order : ℕ, ∃ E : PrefixData B.E, L.Controlled E
      (fun a => min 1 |B.E.samples (B.segment.outputSlot i B.regular.1.slots) (S.clock a)|) order none)
    (active : 0 < B.segment.shape.length) (s : ℕ) (le : s ≤ B.segment.changes.length)
    (start : B.segment.structuralIndex s = 0) (stored : (B.segment.earlier_stage s).StoresOrdinary) :
    let C := B.segment.extend S
    ∃ (M : Layout C 0 C.retention.addedCount) (regular : M.Regular),
      D.UnitAt (C.outputSlot i regular.1.slots) ∧
        ∀ order : ℕ, ∃ E : PrefixData B.I, M.Controlled E
          (fun a => min 1 |X.samples i (C.clock a)|) order none := by
  let C := B.segment.extend S
  let ρ := fun a => min 1 |X.samples i (B.segment.clock a)|
  let η := fun a => min 1 |B.E.samples (B.segment.outputSlot i B.regular.1.slots) (S.clock a)|
  have width : η = B.segment.hitScale ρ := by
    funext a
    dsimp [η,ρ,Segment.hitScale]
    rw [plain.2,Segment.samples_hit B.segment B.regular.1 i]
    rfl
  have hits := B.regular.1.extend lower.1 plain
  have map : C.input = B.segment.input ∘ S.input := by rw [Segment.extend_input,plain.input]
  have clock : C.index = B.segment.index ∘ S.index := by rw [Segment.extend_index,plain.index]
  have free (j : Fin X.k) : C.oldFree j = S.oldFree (B.segment.oldFree j) := by
    rw [plain.oldFree]
    exact Fin.ext rfl
  have valid := B.segment.extend_valid_plain S plain B.regular.2.2.1 lower.2.2.1
  have lowerCount : S.promotionCount = 0 := by
    have size := S.retention.addedCount_size
    have count : S.retention.addedCount = r := by simpa using L.addedCount_eq
    have noExtra : S.retention.addedCount = 0 := by omega
    exact lower.count.symm.trans (count.symm.trans noExtra)
  have count : C.retention.addedCount = C.promotionCount := by
    change B.segment.retention.addedCount = C.promotionCount
    rw [B.segment.extend_promotion_count,lowerCount,Nat.add_zero,← B.regular.count]
    simpa using B.layout.addedCount_eq
  obtain ⟨Q,upper⟩ := B.visibleControl ⟨δ,rfl⟩ 0
  obtain ⟨Q',bottom⟩ := control 0
  have paid : B.segment.chargesAtHits ρ := fun γ mem => upper.2.1.moderate_at_hit
    (Eventually.of_forall fun _ => le_min zero_le_one (abs_nonneg _)) γ mem
  have paidLower : S.chargesAtHits η := fun γ mem => bottom.2.1.moderate_at_hit
    (Eventually.of_forall fun _ => le_min zero_le_one (abs_nonneg _)) γ mem
  rw [width] at paidLower
  have charges := Segment.chargesAtHits.extend_plain B.segment S plain lower.1 ρ paid paidLower
  have atStage : C.stage s = B.segment.stage s := B.segment.extend_stage S le
  have storage : (C.earlier_stage s).StoresOrdinary := by
    have transport {U V : Endpoint source} (eq : U=V) (old : B.I.Earlier U) (new : B.I.Earlier V)
        (h : new.StoresOrdinary) : old.StoresOrdinary := by
      subst V
      exact h
    exact transport atStage (C.earlier_stage s) (B.segment.earlier_stage s) stored
  exact B.visible_realization_on_actual_segment calculus positive small S L lower unit control C hits
    (plain.outputSlot_val (B.segment.outputSlot i B.regular.1.slots) lower.1.slots).symm
    (fun x _ => congrFun map x) clock free (B.segment.extend_active S active)
    (B.segment.extend_no_restriction S B.regular.2.1 lower.2.1) valid count charges s
    ((B.segment.extend_structural_index S le).trans start) storage

theorem BoundedPrefix.visible_compose_plain
    (B : BoundedPrefix X i p (.visible δ))
    (calculus : Packages.FormulaPacketClosure source)
    (positive : Visible δ (X.samples i)) (small : Tendsto (X.samples i) atTop (𝓝 0))
    {D : Endpoint source} (S : Segment B.E B.E D) (plain : S.Plain) {r : ℕ} (L : Layout S 0 r)
    (lower : L.Regular)
    (unit : D.UnitAt (S.outputSlot (B.segment.outputSlot i B.regular.1.slots) lower.1.slots))
    (control : ∀ order : ℕ, ∃ E : PrefixData B.E, L.Controlled E
      (fun a => min 1 |B.E.samples (B.segment.outputSlot i B.regular.1.slots) (S.clock a)|) order none)
    (active : 0 < B.segment.shape.length) (s : ℕ) (le : s ≤ B.segment.changes.length)
    (start : B.segment.structuralIndex s = 0) (stored : (B.segment.earlier_stage s).StoresOrdinary) :
    VisibleOutput X i := by
  obtain ⟨M,regular,h,controls⟩ :=
    B.visible_realization_compose_plain calculus positive small S plain L lower unit control
      active s le start stored
  exact B.I.reached _ (D.reached _ ⟨B.segment.extend S,_,M,regular,h,controls⟩)

theorem BoundedPrefix.visible_compose_plain_with_rows
    (B : BoundedPrefix X i p (.visible δ))
    (calculus : Packages.FormulaPacketClosure source)
    (positive : Visible δ (X.samples i)) (small : Tendsto (X.samples i) atTop (𝓝 0))
    {D : Endpoint source} (S : Segment B.E B.E D) (plain : S.Plain) {r : ℕ} (L : Layout S 0 r)
    (lower : L.Regular)
    (unit : D.UnitAt (S.outputSlot (B.segment.outputSlot i B.regular.1.slots) lower.1.slots))
    (control : ∀ order : ℕ, ∃ E : PrefixData B.E, L.Controlled E
      (fun a => min 1 |B.E.samples (B.segment.outputSlot i B.regular.1.slots) (S.clock a)|) order none)
    (active : 0 < B.segment.shape.length) (s : ℕ) (le : s ≤ B.segment.changes.length)
    (start : B.segment.structuralIndex s = 0) (stored : (B.segment.earlier_stage s).StoresOrdinary)
    (rows : B.segment.retention.PrimitiveRowModels) : VisibleOutputWithPrimitiveRows X i := by
  obtain ⟨M,regular,h,controls⟩ :=
    B.visible_realization_compose_plain calculus positive small S plain L lower unit control
      active s le start stored
  exact B.I.reached _ (D.reached _ ⟨B.segment.extend S,_,M,regular,h,controls,rows⟩)

#print axioms Retention.addedCount_size
#print axioms Layout.addedCount_eq
#print axioms Segment.extend_promotion_count
#print axioms Segment.extend_no_restriction
#print axioms Segment.extend_active
#print axioms BoundedPrefix.visible_realization_compose_plain
#print axioms BoundedPrefix.visible_compose_plain_with_rows
#print axioms BoundedPrefix.visible_compose_plain

end InductionCases
end Hilbert16.CleanRoom
