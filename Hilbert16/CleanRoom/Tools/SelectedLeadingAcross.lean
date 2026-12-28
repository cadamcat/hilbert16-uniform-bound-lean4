import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CoarseCut
import Hilbert16.CleanRoom.CommonCorrection
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.EmptyRecords
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.IdentityLayout
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReadingCut
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedLeadingSize
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StableAdjustment
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.BoundedCompositeBlock
import Hilbert16.CleanRoom.Tools.BoundedCompositeFamily
import Hilbert16.CleanRoom.Tools.CenterRecordAtInitial
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.CoarseRootProduct
import Hilbert16.CleanRoom.Tools.CompositeMembersAcross
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.FrontStoreAllow
import Hilbert16.CleanRoom.Tools.FrontStoreAnchor
import Hilbert16.CleanRoom.Tools.IdentityLateCorrections
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.ReplayedShapes
import Hilbert16.CleanRoom.Tools.RetestKeepsSlices
import Hilbert16.CleanRoom.Tools.RetestsStagesFront
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.RoomAcrossOfSlice
import Hilbert16.CleanRoom.Tools.SelectedLeadingFamily
import Hilbert16.CleanRoom.Tools.SlicesOfCuts
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.UnchangedLayout
import Hilbert16.CleanRoom.UnchangedProfile
import Hilbert16.CleanRoom.UnchangedSteps
import Hilbert16.CleanRoom.WidthScale
/-! # The immediate exit across the added free scales

The unrecorded identity member uses a product cut preserving the original
free slices. It needs no record bounds on the variable free inputs.
Source: `05-elimination.tex:593–605,624–626,687–708`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Retention.Starts

variable {X J : Endpoint source} {p : Retention X J} {s v : ℕ → ℕ}
  (hs : StrictMono s) (hv : StrictMono v) (positive : 0 < s 0)
  (start : p.Starts (s ∘ v))

include start hv positive

/-- Retest the selected prefix on an admitted chart, then use an ordinary
product cut to obtain a whole measured family on the same initial power room. -/
theorem selected_measured_family_across (calculus : Packages.FormulaPacketClosure source)
    (i : Fin (X.d+1)) (w : StageWidth J) (reg : w.Regular J)
    (cutsX : X.history.chain.cutsKeepSlices) (cutsJ : J.history.chain.cutsKeepSlices)
    (small : ∀ nz : ¬ (J.slots (p.slot i)).core.tree.array.IsZero,
      ∀ N : ℕ, ∀ᶠ a in atTop,
        |J.leadingSize (p.slot i) nz a| ≤ w.current J (J.anchors.point a) ^ N)
    (room : StageWidth.hasRoom w J.oldFree)
    (M order : ℕ) :
    ∃ (D : PrefixData J) (π : ℕ), ∀ accuracy, Reached source fun E =>
      ∃ (C : Segment X J E) (e : ℕ) (L : Layout C e 0),
        MeasuredMember i (Segment.selectPrefix X s hs) [] (Layout.identity X).records
          p (s ∘ v) w M order accuracy D C L ∧
        List.Forall₂ (Shape.extended p.node p.free) (Segment.selectPrefix X s hs).shape
          ((C.changes.take (Segment.selectPrefix X s hs).changes.length).filterMap Change.shape) ∧
        L.RoomAcrossAdded (C.hitScale (w.current J ∘ J.anchors.point)) π ∧
        L.RecordsAcrossAdded (C.hitScale (w.current J ∘ J.anchors.point)) π accuracy ∧
        RoomIn E.anchors.point (fun _ => 1) 0 (frozenSlice E.oldFree E.anchors.point) E.field.core.realDomain := by
  obtain ⟨pw,power,available⟩ := room
  obtain ⟨U,W,δ,inside,test,pos,fixed⟩ := start.coarse_product_root calculus cutsX cutsJ i reg small M
  have hits : ∀ᶠ a in atTop, J.anchors.point a ∈ productSet U W := by
    filter_upwards [fixed] with a ha
    exact ha _ (J.anchors.admissible a) (by simpa) (fun _ => rfl)
  obtain ⟨N,tail⟩ := eventually_atTop.mp (hits.and start.project_anchors)
  let t (a : ℕ) := a+N
  have ht : StrictMono t := fun a b h => Nat.add_lt_add_right h _
  have points (a : ℕ) : J.anchors.point (t a) ∈ productSet U W :=
    (tail _ (Nat.le_add_left N a)).1
  have proj (a : ℕ) : p.project (J.anchors.point (t a)) = X.anchors.point ((s ∘ v) (t a)) :=
    (tail _ (Nat.le_add_left N a)).2
  let K := (J.history.subsequence t ht).endpoint
  have cut := (calculus.1 K).2.2 U W inside points
  obtain ⟨positiveWidth,lim⟩ := reg.vanishes
  have units := positiveWidth.and (lim.eventually (ge_mem_nhds one_pos))
  have restricted := available.cut_of_fixed_radius units pos fixed ht.tendsto_atTop
  obtain ⟨c,hc,root⟩ := J.room_frozen_root cutsJ strictMono_id
    (ρ := fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
  have old : RoomIn J.anchors.point (fun _ => 1) 0 (frozenSlice J.oldFree J.anchors.point) J.field.core.realDomain :=
    ⟨c,hc,by simpa only [region, Function.comp_id, one_pow] using root⟩
  let C := start.restricted ht cut points
  let E := (J.selectedCut ht cut points).endpoint
  have fixedRoom : RoomIn E.anchors.point (fun _ => 1) 0 (frozenSlice E.oldFree E.anchors.point)
      E.field.core.realDomain := by
    have retained : (⇑J.oldFree : Fin k → Fin J.k) = ⇑E.oldFree :=
      funext (J.readingSegment ht cut points).retained_original
    rw [← retained]
    exact old.cut_of_fixed_radius (Eventually.of_forall fun _ => ⟨one_pos, le_rfl⟩)
      pos fixed ht.tendsto_atTop
  let B := Segment.selectPrefix X s hs
  have map : C.atStart = id := (J.readingSegment_maps ht cut points).1
  have tick : J.indexAt E C.earlier = t := (J.readingSegment_maps ht cut points).2
  have same : J.SameInputs E := by
    refine ⟨C.earlier,rfl,?_⟩
    change ∀ x j, C.atStart x j = x j
    rw [map]
    exact fun _ _ => rfl
  have empty : C.shape = [] := rfl
  have hit : C.Hits := start.restricted_hits ht cut points proj fun x hx => (test x hx).1
  let L := C.unchangedLayout same empty
  have valid : L.Regular := Segment.regular_on_cut (C := C) (U := U) (W := W) same empty hit rfl
  let ρ := w.current J ∘ J.anchors.point
  have radius : C.hitScale ρ = ρ ∘ t := by rw [Segment.hitScale,tick]
  have positiveHit : ∀ᶠ a in atTop, 0 < C.hitScale ρ a ∧ C.hitScale ρ a ≤ 1 := by
    rw [radius]
    exact ht.tendsto_atTop.eventually units
  have roomHit : RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point)
      E.field.core.realDomain := by
    rw [radius]
    obtain ⟨c, hc, room⟩ := restricted
    exact ⟨c, hc, room.mono fun a ha x hx => ha ⟨hx.1, fun j => by
      have e : C.oldFree (X.oldFree j) = J.oldFree j := C.retained_original j
      change x (Fin.natAdd J.n (J.oldFree j)) =
        (J.anchors.point ∘ t) a (Fin.natAdd J.n (J.oldFree j))
      rw [← e]
      exact hx.2 (X.oldFree j)⟩⟩
  have roomRoot : RoomIn E.anchors.point (C.hitScale ρ) pw
      (frozenSlice (fun j => C.oldFree (X.oldFree j)) E.anchors.point) E.field.core.realDomain := by
    rw [radius, show (fun j => C.oldFree (X.oldFree j)) = E.oldFree from funext C.retained_original]
    exact restricted
  have paid : C.chargesAtHits ρ := by
    intro γ seen
    change γ ∈ ([] : List (Space J.m)) at seen
    cases seen
  have bounds := Segment.unchanged_controlled calculus same empty hit valid.2.1 paid
    (by rw [radius]; exact lim.comp ht.tendsto_atTop) positiveHit power roomHit order
  have field : ∀ x ∈ E.field.core.realDomain,
      0 < w.current J (C.atStart x) ∧
        |(E.slots (C.outputSlot i valid.1.slots)).value x| ≤ w.current J (C.atStart x) ^ M := by
    intro x hx
    rw [map]
    obtain ⟨_,hpos,bound⟩ := test x hx
    refine ⟨hpos,?_⟩
    have value := C.earlier.slot (p.slot i) (C.outputSlot i valid.1.slots) rfl x hx
    change (E.slots (C.outputSlot i valid.1.slots)).value x = (J.slots (p.slot i)).value (C.atStart x) at value
    rw [map] at value
    rw [value]
    exact bound
  have gstart := start.paired_selection hs hv positive ht
  have hK : K.Earlier E := (J.history.subsequence t ht).narrow_earlier U W cut points
  have Kstage : K = C.stage B.changes.length := by
    change K = E.atStep (J.instructions.length + 1)
    have len : K.path.length = J.instructions.length + 1 := by
      have steps := J.history.subsequence_instructions t ht
      have lens := congrArg List.length steps
      simp only [Endpoint.instructions, List.length_map, List.length_append, List.length_singleton] at lens
      rw [Endpoint.instructions,List.length_map]
      exact lens
    rw [← len, hK.atStep_length]
  have keep : KeepsActive B [] p (s ∘ v) w C := by
    refine ⟨rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
    apply K.reached
    exact ⟨J.history.subsequence_earlier t ht,hK,p.selectAnchors hs ht,v ∘ t,gstart,
      HEq.rfl,HEq.rfl,fun _ => rfl,Kstage,B.changes.length,Segment.QuietPrelude.refl (by change 1 ≤ 2; omega),.nil,Or.inl rfl⟩
  have vclock : ∀ᶠ a in atTop, (X.select s hs).index (v (t a)) = E.index a := by
    filter_upwards [C.reference_clock] with a ha
    change X.index (s (v (t a))) = E.index a
    change X.index ((s ∘ v) (J.indexAt E C.earlier a)) = E.index a at ha
    rw [tick] at ha
    exact ha
  refine ⟨C.unchangedProfile pw, pw, fun accuracy => ?_⟩
  have aligned : C.ReferenceAligned := by
    apply Eventually.of_forall
    intro a
    change C.atStart (J.anchors.point (t a)) = J.anchors.point (J.indexAt E C.earlier a)
    exact (congrFun map (J.anchors.point (t a))).trans
      (congrArg J.anchors.point (congrFun tick a).symm)
  have old := Segment.measured_identity_member (C := C) i w reg M accuracy empty valid
    (L.exogenousAnchorsKept_of_aligned aligned) field bounds
  obtain ⟨ok,_,consumes,records,extra,field,control,exogenous,_,_,_⟩ := old
  apply E.reached
  refine ⟨C,_,L,⟨ok,keep,consumes,records,extra,field,control,exogenous,v ∘ t,vclock,?_⟩,
    Segment.first_of_empty B C p.node p.free rfl empty,
    L.roomAcross_of_roomIn hit roomRoot (positiveHit.mono fun _ h => h.1),
    L.recordsAcrossAdded_empty (positiveHit.mono fun _ h => h.1.le) pw accuracy, fixedRoom⟩
  exact L.recordError_empty ((Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually
    (reg.vanishes.1.mono fun _ h => h.le)) _ accuracy

end Retention.Starts

namespace InductionCases

/-- The identity exit on every admitted chart: after a selection along
which the leading monomial is negligible, the selected block with no
record is the active choice, and every admitted chart with a comparable
regular width and room receives a measured member at every accuracy. -/
theorem selected_leading_family_across (calculus : Packages.FormulaPacketClosure source)
    (X : Endpoint source) (i : Fin (X.d+1)) (δ : NumericalWidth)
    (cutsX : X.history.chain.cutsKeepSlices) (s : ℕ → ℕ) (hs : StrictMono s) (positive : 0 < s 0)
    (small : ∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
      FloorNegligible (alongFloor δ s hs) (X.leadingSize i nz ∘ s)) :
    CoarseFamilyAcross X i δ := by
  have index : X.indexAt (X.select s hs) (Segment.selectPrefix X s hs).earlier = s := by
    erw [X.history.subsequence_indexAt s hs (Segment.selectPrefix X s hs).earlier]
  apply X.reached
  apply (X.select s hs).reached
  obtain ⟨_,refs⟩ := Segment.selectPrefix_committed X i s hs
  have aligned : X.AnchorsKept (X.select s hs) (Segment.selectPrefix X s hs).earlier := by
    unfold Endpoint.AnchorsKept
    apply Eventually.of_forall
    intro a
    erw [X.history.subsequence_inputAt s hs (Segment.selectPrefix X s hs).earlier,
      X.history.subsequence_indexAt s hs (Segment.selectPrefix X s hs).earlier]
    rfl
  refine ⟨Segment.selectPrefix X s hs,0,(Layout.identity X).records,[],
    X.indexAt (X.select s hs) (Segment.selectPrefix X s hs).earlier,
    ⟨⟨fun i => by simp [Segment.selectPrefix,Retention.identity],fun j hj => (hj ⟨j,rfl⟩).elim⟩,
    (Retention.Closed.unchanged X : (Retention.identity X).Closed id),
    ((Segment.selectPrefix X s hs).retestsStages_identity rfl rfl).noQuietStores,
    Retention.identity_lateAddedAlong X _,Retention.identity_lastKind X,
    ⟨id,strictMono_id,rfl,aligned.along tendsto_id⟩,
    ⟨1,le_rfl,X.room_frozen_root cutsX
      (Endpoint.indexAt_strictMono _) (fun _ => (δ.positive _).le) (fun _ => δ.small _)⟩,
    Retention.identity_startRoomAlong X _ _⟩, refs, ?_⟩
  intro J p v hv admitted closed _ w reg moderate comparable room M order
  rw [index] at admitted comparable ⊢
  have start : p.Starts (s ∘ v) := admitted.starts
  obtain ⟨positiveWidth,lim⟩ := reg.vanishes
  have units : ∀ᶠ a in atTop, 0 < (w.current J ∘ J.anchors.point) a ∧
      (w.current J ∘ J.anchors.point) a ≤ 1 :=
    positiveWidth.and (lim.eventually (ge_mem_nhds one_pos))
  have below : ∀ᶠ a in atTop, (δ.value ∘ (Segment.selectPrefix X s hs).clock ∘ s ∘ v) a < 1 :=
    ((δ.tends_zero.comp (hs.comp hv).tendsto_atTop).eventually (gt_mem_nhds one_pos))
  obtain ⟨K,power⟩ := comparable.floor_pow_le units (fun a => δ.positive _) below
  have negligible (nz' : ¬ (J.slots (p.slot i)).core.tree.array.IsZero) :
      ∀ N : ℕ, ∀ᶠ a in atTop,
        |J.leadingSize (p.slot i) nz' a| ≤ w.current J (J.anchors.point a) ^ N := by
    have nz : ¬ (X.slots i).core.tree.array.IsZero := fun h => nz' (start.formal_zero h)
    obtain ⟨_,read⟩ := start.leading_size nz
    intro N
    filter_upwards [read,power,hv.tendsto_atTop.eventually (small nz (K*N))] with a reading lower bound
    change ‖X.leadingSize i nz (s (v a))‖ ≤ δ.value (s (v a)) ^ (K*N) at bound
    change δ.value (s (v a)) ^ K ≤ w.current J (J.anchors.point a) at lower
    rw [Real.norm_eq_abs,pow_mul] at bound
    rw [reading]
    exact bound.trans (pow_le_pow_left₀ (pow_pos (δ.positive _) _).le lower N)
  have cutsJ := closed.closed.toClosed.cutsKeepSlices cutsX
  obtain ⟨D, π, members⟩ := start.selected_measured_family_across hs hv positive calculus i w reg
    cutsX cutsJ negligible room M (max order 2)
  refine ⟨D, π, fun accuracy => ?_⟩
  apply Reached.elim (members accuracy)
  rintro E ⟨C,e,L,member,first,roomL,recordsL,fixedRoom⟩
  exact E.reached _ ⟨C,e,L,0,Or.inl rfl,member,member.record_error_at_initial aligned start,first,roomL,recordsL,fixedRoom⟩

end InductionCases

#print axioms Retention.Starts.selected_measured_family_across
#print axioms InductionCases.selected_leading_family_across

end Hilbert16.CleanRoom
