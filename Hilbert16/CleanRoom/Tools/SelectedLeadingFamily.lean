import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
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
import Hilbert16.CleanRoom.CoarseProduct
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
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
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
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedLeadingSize
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.BlockRoom
import Hilbert16.CleanRoom.Tools.CenterRecordAtInitial
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.IdentityLateCorrections
import Hilbert16.CleanRoom.Tools.RecursionGeneralCoarse
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.ReplayedShapes
import Hilbert16.CleanRoom.Tools.RetestsStagesFront
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.ThicknessFamilyCases
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.UnchangedLayout
import Hilbert16.CleanRoom.UnchangedProfile
import Hilbert16.CleanRoom.UnchangedSteps
import Hilbert16.CleanRoom.WidthScale
/-! # The identity exit on every admitted chart

If both formal arrays vanish, or the leading monomial is negligible
along a selection, the identity chart already gives the field bound
after every realization: on every chart which replays the selected
start, a product cut of the initial room hits the input with no
structural change, and no record is requested.
Source: `05-elimination.tex:593–605,636–673,690–712`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- A width with comparable logarithm is at least a fixed power of the
floor. -/
theorem ComparableLogs.floor_pow_le {ρ δ : ℕ → ℝ} (h : ComparableLogs ρ δ)
    (hρ : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1) (hδ : ∀ a, 0 < δ a) (hδ1 : ∀ᶠ a in atTop, δ a < 1) :
    ∃ K : ℕ, ∀ᶠ a in atTop, δ a ^ K ≤ ρ a := by
  obtain ⟨c,K,_,_,ev⟩ := h
  refine ⟨⌈K⌉₊,?_⟩
  filter_upwards [ev,hρ,hδ1] with a ⟨_,up⟩ ⟨pos,le1⟩ lt1
  have lδ : Real.log (δ a) < 0 := Real.log_neg (hδ a) lt1
  have lρ : Real.log (ρ a) ≤ 0 := Real.log_nonpos pos.le le1
  rw [abs_of_nonpos lρ,abs_of_neg lδ] at up
  have hK : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  have key : (⌈K⌉₊ : ℝ) * Real.log (δ a) ≤ Real.log (ρ a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) (neg_nonneg.mpr lδ.le)]
  rw [← Real.log_le_log_iff (pow_pos (hδ a) _) pos,Real.log_pow]
  exact key

/-- The measured part of the unrecorded identity member. -/
theorem Segment.measured_identity_member {X J E : Endpoint source} {C : Segment X J E} {e order : ℕ}
    {L : Layout C e 0} {D : PrefixData J} (i : Fin (X.d + 1)) (w : StageWidth J)
    (reg : w.Regular J) (M acc : ℕ) (empty : C.shape = [])
    (valid : L.Regular) (exogenous : L.ExogenousAnchorsKept)
    (field : ∀ x ∈ E.field.core.realDomain,
      let r := w.current J (C.atStart x)
      0 < r ∧ |(E.slots (C.outputSlot i valid.1.slots)).value x| ≤ r ^ M)
    (bounds : L.Controlled D (w.current J ∘ J.anchors.point) order none) :
    MeasuredMember i (Segment.identity X) [] (Layout.identity X).records
      C.retention C.clock w M order acc D C L := by
  have pos : ∀ᶠ a in atTop, 0 ≤ C.hitScale (w.current J ∘ J.anchors.point) a :=
    (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually
      (reg.vanishes.1.mono fun _ h => h.le)
  refine ⟨valid, C.keeps_identity w empty, L.consumes_empty, fun j => Fin.elim0 j,
    ?_, field, bounds.empty_records pos acc, exogenous, C.index, C.reference_clock,
    L.recordError_empty pos _ acc⟩
  intro j
  refine ⟨fun h => (L.added j).mp (.inr h), fun h => ?_⟩
  rcases (L.added j).mpr h with ⟨i, _⟩ | extra
  · exact Fin.elim0 i
  exact extra

namespace Retention.Starts

variable {X J : Endpoint source} {p : Retention X J} {s v : ℕ → ℕ}
  (hs : StrictMono s) (hv : StrictMono v) (positive : 0 < s 0)
  (start : p.Starts (s ∘ v))

include start hv positive

/-- Retest the selected prefix on an admitted chart, then use an ordinary
product cut to obtain a whole measured family on the same initial power room. -/
theorem selected_measured_family (calculus : Packages.FormulaPacketClosure source)
    (i : Fin (X.d+1)) (w : StageWidth J) (reg : w.Regular J)
    (small : ∀ nz : ¬ (J.slots (p.slot i)).core.tree.array.IsZero,
      ∀ N : ℕ, ∀ᶠ a in atTop,
        |J.leadingSize (p.slot i) nz a| ≤ w.current J (J.anchors.point a) ^ N)
    (room : ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn J.anchors.point (w.current J ∘ J.anchors.point)
      pw (frozenSlice p.free J.anchors.point) J.field.core.realDomain)
    (M order : ℕ) :
    ∃ D : PrefixData J, ∀ accuracy, Reached source fun E =>
      ∃ (C : Segment X J E) (e : ℕ) (L : Layout C e 0),
        MeasuredMember i (Segment.selectPrefix X s hs) [] (Layout.identity X).records
          p (s ∘ v) w M order accuracy D C L ∧
        List.Forall₂ (Shape.extended p.node p.free) (Segment.selectPrefix X s hs).shape
          ((C.changes.take (Segment.selectPrefix X s hs).changes.length).filterMap Change.shape) := by
  obtain ⟨pw,power,available⟩ := room
  obtain ⟨U,W,δ,inside,test,pos,fixed⟩ := start.coarse_product calculus i reg small M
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
  let C := start.restricted ht cut points
  let E := (J.selectedCut ht cut points).endpoint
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
  refine ⟨C.unchangedProfile pw,fun accuracy => ?_⟩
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
    Segment.first_of_empty B C p.node p.free rfl empty⟩
  exact L.recordError_empty ((Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually
    (reg.vanishes.1.mono fun _ h => h.le)) _ accuracy

end Retention.Starts

namespace InductionCases

/-- The identity exit on every admitted chart: after a selection along
which the leading monomial is negligible, the selected block with no
record is the active choice, and every admitted chart with a comparable
regular width and room receives a measured member at every accuracy. -/
theorem selected_leading_family (source : RootCertificate P A) : SelectedLeadingFamily source := by
  intro calculus X i δ s hs positive small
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
    ⟨fun i => by simp [Segment.selectPrefix,Retention.identity],fun j hj => (hj ⟨j,rfl⟩).elim⟩,
    (Retention.Closed.unchanged X : (Retention.identity X).Closed id),
    ((Segment.selectPrefix X s hs).retestsStages_identity rfl rfl).noQuietStores,
    Retention.identity_lateAddedAlong X _,Retention.identity_lastKind X,refs,
    ⟨id,strictMono_id,rfl,aligned.along tendsto_id⟩,
    ⟨1,le_rfl,X.room_frozen_all _ (fun j => ⟨j,rfl⟩)
      (Endpoint.indexAt_strictMono _) (fun _ => (δ.positive _).le) (fun _ => δ.small _)⟩,
    Retention.identity_startRoomAlong X _ _,?_⟩
  intro J p v hv admitted _ w reg moderate comparable room M order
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
  obtain ⟨D,members⟩ := start.selected_measured_family hs hv positive calculus i w reg negligible
    room M (max order 2)
  refine ⟨D,fun accuracy => ?_⟩
  apply Reached.elim (members accuracy)
  rintro E ⟨C,e,L,member,first⟩
  exact E.reached _ ⟨C,e,L,0,Or.inl rfl,member,member.record_error_at_initial aligned start,first⟩

/-- The immediate exit for the coarse family. -/
theorem immediate_family (origin : RootCertificate P A) :
    ImmediateWith origin (fun Y j θ => CoarseFamily Y j θ) := by
  intro given X i δ small
  have hs : StrictMono (fun a : ℕ => a+1) := fun _ _ h => Nat.succ_lt_succ h
  exact selected_leading_family origin.prepared given.1 X i δ (fun a => a+1) hs (Nat.succ_pos 0)
    fun nz => negligible_reindex (small nz) _ hs

end InductionCases

#print axioms ComparableLogs.floor_pow_le
#print axioms Segment.measured_identity_member
#print axioms Retention.Starts.selected_measured_family
#print axioms InductionCases.selected_leading_family
#print axioms InductionCases.immediate_family

end Hilbert16.CleanRoom
