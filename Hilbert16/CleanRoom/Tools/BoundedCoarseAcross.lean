import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.ArmedCorrections
import Hilbert16.CleanRoom.Tools.BoundedCoarseReduction
import Hilbert16.CleanRoom.Tools.BoundedCompositeArmed
import Hilbert16.CleanRoom.Tools.BoundedCompositeFamily
import Hilbert16.CleanRoom.Tools.CenterChartCases
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedBoundedRequest
import Hilbert16.CleanRoom.Tools.ClosedFreeResiduals
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedStartRoomProof
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.PaddedChain
import Hilbert16.CleanRoom.Tools.PaddedEndpoint
import Hilbert16.CleanRoom.Tools.PaddedLift
import Hilbert16.CleanRoom.Tools.PaddedQuietCopy
import Hilbert16.CleanRoom.Tools.QuietKeepsRoom
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.SelectedLeadingAcross
import Hilbert16.CleanRoom.Tools.StartRoomAlongWith
import Hilbert16.CleanRoom.Tools.StoredStartRecords
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.ZeroAfterAnchors
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The composition of the bounded case for the family across the added scales

In the coarse mode of the bounded case the smaller family lives at the padded
end of the lift. The lift with its scalings read as their widths and padded
with a selection before each correction ends there, and it keeps what the lift
keeps: its closed start, its records, its room, its alignment, its hit scale and
its clock, with a regular layout whose inverse Jacobian is bounded by the old
bounds. The composition of the structural prefix with that padded lift and the
smaller family is then the family at the active chart, when the leading size of
the active slot is visible along the clock of the prefix and the lift and the
prefix is charged in it.
Source: `05-elimination.tex:653–656,750–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination InductionCases

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- A structural list holds no promotion. -/
theorem Segment.promotionCount_zero_of_structural {source : RootCertificate P A} {U V D : Endpoint source}
    (S : Segment U V D) (structural : ∀ c ∈ S.changes, c.Structural) : S.promotionCount = 0 := by
  unfold Segment.promotionCount
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c mem
  have h := List.mem_filter.mp mem
  have ok := structural c h.1
  cases c <;> first | exact ok | contradiction | simp at h

/-- The floor read along equal clocks is the same floor. -/
theorem alongFloor_congr (δ : NumericalWidth) {f g : ℕ → ℕ} (h : f = g) (hf : StrictMono f)
    (hg : StrictMono g) : alongFloor δ f hf = alongFloor δ g hg := by
  subst h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A start anchored at its hits stays anchored on the padded endpoint. -/
theorem Segment.ReferenceAligned.padded' {source : RootCertificate P A} {Z I E : Endpoint source}
    {C : Segment Z I E} (h : C.ReferenceAligned) : C.padded.ReferenceAligned := by
  have hi := C.earlier.padAfter_indexAt (depth := I.path.length) le_rfl
  have hm := C.earlier.padAfter_inputAt (depth := I.path.length) le_rfl
  filter_upwards [h] with a ha
  show I.inputAt (E.padAfter I.path.length) (C.earlier.padAfter le_rfl) (E.anchors.point a) =
    I.anchors.point (I.indexAt (E.padAfter I.path.length) (C.earlier.padAfter le_rfl) a)
  rw [hm, hi]
  exact ha

/-- A plain prefix with exact hits keeps the anchors of its start. -/
theorem Segment.Plain.anchorsKept_of_hits' {source : RootCertificate P A} {U E : Endpoint source}
    {S : Segment U U E} (plain : S.Plain) (hits : S.Hits) : U.AnchorsKept E S.earlier := by
  refine Eventually.of_forall fun a => ?_
  change S.atStart (E.anchors.point a) = U.anchors.point (U.indexAt E S.earlier a)
  rw [← plain.input, ← plain.index, hits.exact_hit]

/-- The composition of the bounded case for the family across the added scales
at an active chart whose explicit cuts keep the slices about its anchors: the
statement of `BoundedCoarseComposition` with that premise on the active chart.
Source: `05-elimination.tex:623–626,654–656,793–816`. -/
def BoundedCoarseCompositionAcross (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X W' U' D : Endpoint origin.prepared) (i : Fin (X.d+1)) (r : ℕ) (δ : NumericalWidth)
    (C : Segment X X W') (receipt : RegularPrefixReceipt C i r) (VV : Segment W' U' D) (q : ℕ)
    (M : Layout VV 0 q) (ok : M.Regular) (profile : PrefixData U') (ρ : ℕ → ℝ),
    1 < r → active X i (.coarse δ) r → X.history.chain.cutsKeepSlices → (∀ c ∈ C.changes, c.Structural) →
    (∃ A : List Instruction, (∀ q ∈ A, q ≠ .adjust) ∧ (∃ q ∈ A.head?, ¬ q.Opens) ∧
      W'.instructions.drop X.path.length = A ++ [.select, .adjust]) →
    VV.retention.Closed VV.clock → VV.StoredStart → PrefixInvariant VV profile ρ (r-1) →
    M.Bounds (VV.hitScale ρ) (r-1) (profile.powers profile.shape.length) none →
    (∀ a, 0 < VV.hitScale ρ a) → Tendsto (VV.hitScale ρ) atTop (𝓝 0) →
    Visible (alongFloor δ (C.index ∘ VV.index) (receipt.hits.strict.comp ok.1.strict)) (VV.hitScale ρ) →
    VV.KeepsRoom ρ → VV.retention.NoQuietStores →
    (∃ (c : ℝ) (pw : ℕ), 0 < c ∧
      VV.retention.StartRoomAlongWith (U'.indexAt D VV.earlier) (VV.hitScale ρ) c pw) →
    VV.ReferenceAligned → U'.instructions[0]? = some .select → U'.instructions[1]? = some .adjust →
    1 ≤ (U'.path.drop 2).countP (fun y => y.instruction.isAdjust) →
    U'.StillAfter 2 (fun q : InputPlace => (∃ l < U'.n - W'.n, q = .ordinary l) ∨
      (∃ j ∈ VV.retention.freshFree, q = .free j)) →
    (∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
      Visible (alongFloor δ (C.index ∘ VV.index) (receipt.hits.strict.comp ok.1.strict))
        (X.leadingSize i nz ∘ (C.index ∘ VV.index))) →
    CoarseFamilyAcross (D.padAfter U'.path.length) (VV.outputSlot (C.outputSlot i receipt.hits.slots) ok.1.slots)
      (alongFloor δ (C.index ∘ VV.index) (receipt.hits.strict.comp ok.1.strict)) →
    CoarseFamilyAcross X i δ

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The composition of the bounded case for the family across the added
scales, when the leading size of the active slot is visible along the clock of
the prefix and the lift and the prefix is charged in it. -/
theorem bounded_coarse_composition_across {origin : RootCertificate P A}
    (solved : SolvedRoomCofinal origin.prepared) (arrays : PureSelectedGraphArrays origin.prepared)
    (avail : available origin)
    {X W' U' D : Endpoint origin.prepared} {i : Fin (X.d+1)} {r : ℕ} {δ : NumericalWidth}
    (C : Segment X X W') (receipt : RegularPrefixReceipt C i r) (cuts : X.history.chain.cutsKeepSlices)
    (VV : Segment W' U' D) {q : ℕ}
    (M : Layout VV 0 q) (ok : M.Regular) (profile : PrefixData U') (ρ : ℕ → ℝ)
    (act : active X i (.coarse δ) r) (structural : ∀ c ∈ C.changes, c.Structural)
    (shape : ∃ A : List Instruction, (∀ q ∈ A, q ≠ .adjust) ∧ (∃ q ∈ A.head?, ¬ q.Opens) ∧
      W'.instructions.drop X.path.length = A ++ [.select, .adjust])
    (closedV : VV.retention.Closed VV.clock) (stored : VV.StoredStart)
    (inv : PrefixInvariant VV profile ρ (r-1))
    (bounds : M.Bounds (VV.hitScale ρ) (r-1) (profile.powers profile.shape.length) none)
    (hpos : ∀ a, 0 < VV.hitScale ρ a)
    (visible : Visible (alongFloor δ (C.index ∘ VV.index) (receipt.hits.strict.comp ok.1.strict)) (VV.hitScale ρ))
    (roomV : VV.KeepsRoom ρ) (quietV : VV.retention.NoQuietStores) (alignedV : VV.ReferenceAligned)
    (sel : U'.instructions[0]? = some .select) (frontU : U'.instructions[1]? = some .adjust)
    (laterAdj : 1 ≤ (U'.path.drop 2).countP (fun y => y.instruction.isAdjust))
    (still : U'.StillAfter 2 (fun q : InputPlace => (∃ l < U'.n - W'.n, q = .ordinary l) ∨
      (∃ j ∈ VV.retention.freshFree, q = .free j)))
    (vis : ∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
      Visible (alongFloor δ (C.index ∘ VV.index) (receipt.hits.strict.comp ok.1.strict))
        (X.leadingSize i nz ∘ (C.index ∘ VV.index)))
    (leadC : ∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
      C.chargesAtHits (fun a => min 1 (X.leadingSize i nz (C.clock a))))
    (smaller : CoarseFamilyAcross (D.padAfter U'.path.length)
      (VV.outputSlot (C.outputSlot i receipt.hits.slots) ok.1.slots)
      (alongFloor δ (C.index ∘ VV.index) (receipt.hits.strict.comp ok.1.strict))) :
    CoarseFamilyAcross X i δ := by
  obtain ⟨nz, _⟩ := act.2.2.1
  obtain ⟨M', okM', jacM', chargedV', storesV', hidx, _, _, width⟩ :=
    VV.padded_lift ok bounds inv hpos stored.storesRecords
  have eHit : VV.asThickness.padded.hitScale ρ = VV.hitScale ρ := funext width
  have eIdx : C.index ∘ VV.asThickness.padded.index = C.index ∘ VV.index := by rw [hidx]
  have hτ : StrictMono (C.index ∘ VV.index) := receipt.hits.strict.comp ok.1.strict
  have hτ' : StrictMono (C.index ∘ VV.asThickness.padded.index) := eIdx ▸ hτ
  have fl : alongFloor δ (C.index ∘ VV.asThickness.padded.index) hτ' = alongFloor δ (C.index ∘ VV.index) hτ :=
    alongFloor_congr δ eIdx hτ' hτ
  have le : U'.path.length ≤ D.instructions.length := by
    have h := congrArg List.length VV.expands
    rw [List.length_append] at h
    have e : U'.instructions.length = U'.path.length := List.length_map _
    omega
  have armedV : ∀ a, Instruction.ArmedCorrections a ((D.padAfter U'.path.length).instructions.drop U'.path.length) := by
    intro a
    rw [Endpoint.padAfter_instructions, padInstructions_drop _ _ le]
    exact ArmedCorrections.padded a _
  have alignedT : VV.asThickness.ReferenceAligned := alignedV
  exact bounded_composite_family solved avail.1 arrays C receipt cuts structural
    (C.promotionCount_zero_of_structural structural) shape nz (receipt.plain.anchorsKept_of_hits' receipt.hits)
    VV.asThickness.padded closedV quietV alignedT.padded' okM'.1
    (Segment.padded_keepsRoom _ (Segment.asThickness_keepsRoom VV roomV))
    (fun a => by rw [width a]; exact hpos a) M' okM' jacM' chargedV' storesV' armedV sel frontU laterAdj still
    δ hτ' (by rw [fl, eHit]; exact visible) (by rw [fl, eIdx]; exact vis nz) (leadC nz)
    (by rw [fl]; exact smaller)

set_option backward.isDefEq.respectTransparency false in
/-- The composition of the bounded case holds for the family across the added
scales at an active chart whose explicit cuts keep the slices about its anchors. -/
theorem boundedCoarseComposition_across {origin : RootCertificate P A}
    (solved : SolvedRoomCofinal origin.prepared) (arrays : PureSelectedGraphArrays origin.prepared) :
    BoundedCoarseCompositionAcross origin := by
  intro avail X W' U' D i r δ C receipt VV q M ok profile ρ _ act cuts structural shape closedV stored inv bounds hpos _
    visible roomV quietV _ alignedV sel frontU laterAdj still vis smaller
  exact bounded_coarse_composition_across solved arrays avail C receipt cuts VV M ok profile ρ act structural
    shape closedV stored inv bounds hpos visible roomV quietV alignedV sel frontU laterAdj still vis
    (fun nz => receipt.leadCharges avail.1 act.2.2.2.1 nz) smaller

/-- The coarse assertion of the induction at charts whose cuts keep the
original free slices. -/
def CoarseOnSlices {source : RootCertificate P A}
    (X : Endpoint source) (i : Fin (X.d+1)) (δ : NumericalWidth) : Prop :=
  X.history.chain.cutsKeepSlices → CoarseFamilyAcross X i δ

theorem selectedLeading_onSlices {origin : RootCertificate P A} :
    SelectedLeadingWith origin CoarseOnSlices := by
  intro given X i δ s hs positive small cuts
  exact selected_leading_family_across given.1 X i δ cuts s hs positive small

/-- The bounded coarse case with the slice condition at its active chart.
The lift and its front copy supply that condition to the smaller call. -/
theorem boundedCoarse_from_coarse_onSlices {origin : RootCertificate P A}
    (solved : SolvedRoomCofinal origin.prepared) (arrays : PureSelectedGraphArrays origin.prepared) :
    BoundedCoarseFromCoarse origin CoarseOnSlices := by
  have fixed : ClosedResidualsFixed origin.prepared := closedResidualsFixed solved
  refine boundedCoarse_of_composition fixed selectedLeading_onSlices (frontRecordsCopy fixed) ?_
  intro avail X W' U' D i r δ C receipt VV q M ok profile ρ high act structural shape
    closedV stored inv bounds hpos decay visible roomV quietV start alignedV sel frontU laterAdj
    still vis cutsD smaller cuts
  exact boundedCoarseComposition_across solved arrays avail X W' U' D i r δ C receipt VV q M ok profile ρ
    high act cuts structural shape closedV stored inv bounds hpos decay visible roomV quietV start
    alignedV sel frontU laterAdj still vis (smaller (cutsD cuts))

theorem boundedCoarse_onSlices {origin : RootCertificate P A}
    (solved : SolvedRoomCofinal origin.prepared) (arrays : PureSelectedGraphArrays origin.prepared) :
    BoundedCoarse origin CoarseOnSlices :=
  (boundedCoarse_from_coarse_onSlices solved arrays).toBoundedCoarse

#print axioms Segment.promotionCount_zero_of_structural
#print axioms alongFloor_congr
#print axioms Segment.ReferenceAligned.padded'
#print axioms Segment.Plain.anchorsKept_of_hits'
#print axioms bounded_coarse_composition_across
#print axioms boundedCoarseComposition_across
#print axioms selectedLeading_onSlices
#print axioms boundedCoarse_from_coarse_onSlices
#print axioms boundedCoarse_onSlices

end Hilbert16.CleanRoom
