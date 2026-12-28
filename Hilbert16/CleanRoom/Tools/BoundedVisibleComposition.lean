import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.BoundedCompositionLayout
import Hilbert16.CleanRoom.Tools.BoundedSquareComposition
import Hilbert16.CleanRoom.Tools.BoundedTerminalRoom
import Hilbert16.CleanRoom.Tools.CompletedChargeComposition
import Hilbert16.CleanRoom.Tools.PrimitiveRowModels
import Hilbert16.CleanRoom.Tools.PrimitiveVisibleOutput
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.Retest.PrefixSupport
/-! # Visible elimination along the composed calibrated calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X : Endpoint source} {i : Fin (X.d+1)} {p : ℕ} {δ : NumericalWidth}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Once the calibrated prefix is replayed with its exact original
physical map and valid changes, the visible lower answer supplies
all conditioning at the composed hit. The final inverse Jacobian
has the sum of the two previous power losses; the actual lower
power room is exactly the required composed room. -/
theorem BoundedPrefix.visible_realization_on_actual_segment
    (B : BoundedPrefix X i p (.visible δ))
    (calculus : Packages.FormulaPacketClosure source)
    (positive : Visible δ (X.samples i)) (small : Tendsto (X.samples i) atTop (𝓝 0))
    {J I' D : Endpoint source} (S : Segment B.E J D) {r : ℕ} (L : Layout S 0 r)
    (lower : L.Regular)
    (unit : D.UnitAt (S.outputSlot (B.segment.outputSlot i B.regular.1.slots) lower.1.slots))
    (control : ∀ order : ℕ, ∃ E : PrefixData J, L.Controlled E
      (fun a => min 1 |B.E.samples (B.segment.outputSlot i B.regular.1.slots) (S.clock a)|) order none)
    (C : Segment X I' D) (hits : C.Hits)
    (name : (C.retention.slot i).val =
      (S.retention.slot (B.segment.outputSlot i B.regular.1.slots)).val)
    (map : ∀ x ∈ D.field.core.realDomain, C.input x = B.segment.input (S.input x))
    (clock : C.index = B.segment.index ∘ S.index)
    (free : ∀ j, C.oldFree j = S.oldFree (B.segment.oldFree j))
    (active : 0 < C.shape.length) (whole : C.noRestriction)
    (valid : ∀ j c, C.changes[j]? = some c → C.validChange j c)
    (count : C.retention.addedCount = C.promotionCount)
    (charges : C.chargesAtHits (fun a => min 1 |X.samples i (C.clock a)|))
    (s : ℕ) (start : C.structuralIndex s = 0) (stored : (C.earlier_stage s).StoresOrdinary) :
    ∃ (M : Layout C 0 C.retention.addedCount) (regular : M.Regular),
      D.UnitAt (C.outputSlot i regular.1.slots) ∧
        ∀ order : ℕ, ∃ E : PrefixData I', M.Controlled E
          (fun a => min 1 |X.samples i (C.clock a)|) order none := by
  let η := fun a => min 1 |X.samples i (C.clock a)|
  have decay : Tendsto (C.hitScale η) atTop (𝓝 0) := by
    have van := small.comp hits.strict.tendsto_atTop
    have one : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    change Tendsto (fun a => min 1 |X.samples i (C.index a)|) atTop (𝓝 0)
    simpa only [Function.comp_apply,abs_zero,min_eq_right (by norm_num : (0 : ℝ) ≤ 1)] using one.min van.abs
  have units : ∀ᶠ a in atTop, 0 < C.hitScale η a ∧ C.hitScale η a ≤ 1 := by
    obtain ⟨K,_,ev⟩ := positive
    filter_upwards [hits.strict.tendsto_atTop.eventually ev] with a ha
    change 0 < min 1 |X.samples i (C.index a)| ∧ min 1 |X.samples i (C.index a)| ≤ 1
    exact ⟨lt_min one_pos ((pow_pos (δ.positive _) K).trans_le ha),min_le_left _ _⟩
  obtain ⟨Q,lowerControl⟩ := control 0
  obtain ⟨pw,loss,room,jacLower⟩ := B.terminal_room_of_lower S C L Q lowerControl clock free units
  obtain ⟨Q',upperControl⟩ := B.visibleControl ⟨δ,rfl⟩ 0
  obtain ⟨_,_,_,_,bounds⟩ := upperControl
  have jacUpper : B.layout.JacobianBound id B.layout.anchor
      (B.segment.hitScale (fun a => min 1 |X.samples i (B.segment.clock a)|))
      (Q'.powers Q'.shape.length).inverseJacobian := by
    obtain ⟨_,_,_,K,_,_,_,hK,near⟩ := bounds
    exact ⟨K,hK,near.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2.1⟩⟩
  obtain ⟨M,R,invR,normR,_,assemble⟩ := B.composed_layout S C L clock free (stored.extend (C.stage_earlier s))
  have jac := B.jacobian_composition S C L M lower.1 hits map R invR normR assemble clock jacUpper jacLower
  have regular : M.Regular := by
    refine ⟨hits,whole,valid,?_,?_⟩
    · rw [count]
      unfold Segment.promotionCount
      apply congrArg List.length
      apply congrArg (fun f => C.changes.filter f)
      funext c
      cases c <;> rfl
    · obtain ⟨_,_,near⟩ := jac
      exact near.mono fun _ h => h.1
  have controls := M.controlled_of_terminal_room regular calculus η s pw
    ((Q'.powers Q'.shape.length).inverseJacobian+loss) decay units active charges start stored room jac
  refine ⟨M,regular,?_,controls⟩
  have eq : C.outputSlot i regular.1.slots = S.outputSlot (B.segment.outputSlot i B.regular.1.slots) lower.1.slots := Fin.ext name
  rwa [eq]

theorem BoundedPrefix.visible_compose_on_actual_segment
    (B : BoundedPrefix X i p (.visible δ))
    (calculus : Packages.FormulaPacketClosure source)
    (positive : Visible δ (X.samples i)) (small : Tendsto (X.samples i) atTop (𝓝 0))
    {J I' D : Endpoint source} (S : Segment B.E J D) {r : ℕ} (L : Layout S 0 r)
    (lower : L.Regular)
    (unit : D.UnitAt (S.outputSlot (B.segment.outputSlot i B.regular.1.slots) lower.1.slots))
    (control : ∀ order : ℕ, ∃ E : PrefixData J, L.Controlled E
      (fun a => min 1 |B.E.samples (B.segment.outputSlot i B.regular.1.slots) (S.clock a)|) order none)
    (C : Segment X I' D) (hits : C.Hits)
    (name : (C.retention.slot i).val =
      (S.retention.slot (B.segment.outputSlot i B.regular.1.slots)).val)
    (map : ∀ x ∈ D.field.core.realDomain, C.input x = B.segment.input (S.input x))
    (clock : C.index = B.segment.index ∘ S.index)
    (free : ∀ j, C.oldFree j = S.oldFree (B.segment.oldFree j))
    (active : 0 < C.shape.length) (whole : C.noRestriction)
    (valid : ∀ j c, C.changes[j]? = some c → C.validChange j c)
    (count : C.retention.addedCount = C.promotionCount)
    (charges : C.chargesAtHits (fun a => min 1 |X.samples i (C.clock a)|))
    (s : ℕ) (start : C.structuralIndex s = 0) (stored : (C.earlier_stage s).StoresOrdinary) :
    VisibleOutput X i := by
  obtain ⟨M,regular,h,controls⟩ := B.visible_realization_on_actual_segment calculus positive small S L lower unit control
    C hits name map clock free active whole valid count charges s start stored
  exact I'.reached _ (D.reached _ ⟨C,C.retention.addedCount,M,regular,h,controls⟩)

theorem BoundedPrefix.visible_compose_on_actual_segment_with_rows
    (B : BoundedPrefix X i p (.visible δ))
    (calculus : Packages.FormulaPacketClosure source)
    (positive : Visible δ (X.samples i)) (small : Tendsto (X.samples i) atTop (𝓝 0))
    {J I' D : Endpoint source} (S : Segment B.E J D) {r : ℕ} (L : Layout S 0 r)
    (lower : L.Regular)
    (unit : D.UnitAt (S.outputSlot (B.segment.outputSlot i B.regular.1.slots) lower.1.slots))
    (control : ∀ order : ℕ, ∃ E : PrefixData J, L.Controlled E
      (fun a => min 1 |B.E.samples (B.segment.outputSlot i B.regular.1.slots) (S.clock a)|) order none)
    (C : Segment X I' D) (hits : C.Hits)
    (name : (C.retention.slot i).val =
      (S.retention.slot (B.segment.outputSlot i B.regular.1.slots)).val)
    (map : ∀ x ∈ D.field.core.realDomain, C.input x = B.segment.input (S.input x))
    (clock : C.index = B.segment.index ∘ S.index)
    (free : ∀ j, C.oldFree j = S.oldFree (B.segment.oldFree j))
    (active : 0 < C.shape.length) (whole : C.noRestriction)
    (valid : ∀ j c, C.changes[j]? = some c → C.validChange j c)
    (count : C.retention.addedCount = C.promotionCount)
    (charges : C.chargesAtHits (fun a => min 1 |X.samples i (C.clock a)|))
    (s : ℕ) (start : C.structuralIndex s = 0) (stored : (C.earlier_stage s).StoresOrdinary)
    (rows : C.retention.PrimitiveRowModels) : VisibleOutputWithPrimitiveRows X i := by
  obtain ⟨M,regular,h,controls⟩ := B.visible_realization_on_actual_segment calculus positive small S L lower unit control
    C hits name map clock free active whole valid count charges s start stored
  exact I'.reached _ (D.reached _ ⟨C,C.retention.addedCount,M,regular,h,controls,rows⟩)

#print axioms BoundedPrefix.visible_realization_on_actual_segment
#print axioms BoundedPrefix.visible_compose_on_actual_segment_with_rows
#print axioms BoundedPrefix.visible_compose_on_actual_segment

end Hilbert16.CleanRoom.InductionCases
