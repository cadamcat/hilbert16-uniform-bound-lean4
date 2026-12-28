import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonEnd
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SmallerScale
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedLowerCalibration
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.ChronologicalThicknessShape
import Hilbert16.CleanRoom.Tools.CompositeControlledProfile
import Hilbert16.CleanRoom.Tools.CompositeKeepsActive
import Hilbert16.CleanRoom.Tools.CompositeMeasuredPowers
import Hilbert16.CleanRoom.Tools.CompositePhysicalClock
import Hilbert16.CleanRoom.Tools.CorrectedCenterProfile
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.FixedCenterFamily
import Hilbert16.CleanRoom.Tools.FixedProfileBoundaries
import Hilbert16.CleanRoom.Tools.FixedThicknessCorrection
import Hilbert16.CleanRoom.Tools.FixedThicknessOrdinaryCorrection
import Hilbert16.CleanRoom.Tools.InverseTangentRoom
import Hilbert16.CleanRoom.Tools.MatchedThicknessFamily
import Hilbert16.CleanRoom.Tools.MeasuredSelectedThickness
import Hilbert16.CleanRoom.Tools.MeasuredThicknessSuffix
import Hilbert16.CleanRoom.Tools.MeasuredWidthCalibration
import Hilbert16.CleanRoom.Tools.OuterPendingThickness
import Hilbert16.CleanRoom.Tools.PendingLiftedShapes
import Hilbert16.CleanRoom.Tools.PrefixWidthTransfer
import Hilbert16.CleanRoom.Tools.ProductKeepsSlices
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RegularPrefixAcross
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.SelectedCompositeThickness
import Hilbert16.CleanRoom.Tools.SelectedRoomAcross
import Hilbert16.CleanRoom.Tools.SelectedThicknessMember
import Hilbert16.CleanRoom.Tools.SlicesOfCuts
import Hilbert16.CleanRoom.Tools.StoredCenterRead
import Hilbert16.CleanRoom.Tools.ThicknessOrdinaryReadings
/-! # The measured thickness member on a chart which replays the active block

The completed regular prefix and its physical counterpart may start on
any chart which replays the active block, possibly with further stored
names. The scalar names are then matched by their positions instead of
by their counts. Only the measured member is asserted.
Source: `05-elimination.tex:636–685,870–909,931–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination LiftRequest
open scoped Topology

variable {T : Type} {m n k e count pw tolerance order precision accuracy base : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I V J K U Z E : Endpoint source} {center : ActiveCenter source}
  {B : Segment X I V} {A₀ : Segment X X Y} {G : Segment X J K}
  {i : Fin (X.d+1)} {refs : Fin center.count ↪ Fin (I.n+I.k)}
  {p : Retention I J} {t : ℕ → ℕ} {w : StageWidth J} {data : PrefixData J}

/-- The completed regular prefix on a chart which replays the active
block: the actual physical and matched paths, fixed flag inventory
and exact original references. -/
structure AdmittedThicknessPrefix (B : Segment X I V) (A₀ : Segment X X Y) (G : Segment X J K)
    (p : Retention I J) (t : ℕ → ℕ) (w : StageWidth J) (data : PrefixData J)
    (refs : Fin count ↪ Fin (I.n+I.k)) (pw : ℕ) : Prop where
  dimension : J.n=K.n
  ordinary : X.n=Y.n
  free : X.k=Y.k
  structural : ∀ c ∈ G.changes, c.Structural
  keepOrd : ∀ a < J.n-X.n, ∀ sh ∈ G.shape, sh.keeps (.ordinary a) (.ordinary a)
  keep : ∀ i ∉ range G.retention.position, ∀ sh ∈ G.shape, sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i)
  regular : w.Regular J
  kept : J.AnchorsKept K G.earlier
  agrees : data.agrees G
  generators : G.GeneratorsAt K (w.current J ∘ J.anchors.point) data
  physical : A₀.Hits
  plain : A₀.Plain
  active : 0<G.shape.length
  valid : ∀ j c, G.changes[j]?=some c → G.validChange j c
  back : ∃ back : Space (X.n+X.k) → Space Y.n,
    (∀ x ∈ Y.field.core.realDomain, back (A₀.input x)=Y.field.ordinaryInput x) ∧
    ∃ C : ℝ, 0<C ∧ ∀ᶠ i in atTop,
      DifferentiableAt ℝ back (X.anchors.point (A₀.index i)) ∧ ‖fderiv ℝ back (X.anchors.point (A₀.index i))‖≤C
  power : 1≤pw
  room : RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
    (frozenSlice G.retention.free J.anchors.point) J.field.core.realDomain
  quiet : G.QuietPrelude B.changes.length G.changes.length
  clock : G.clock=B.clock ∘ t
  node : ∀ i, G.retention.node i=p.node (B.retention.node i)
  freePosition : ∀ i, G.retention.free i=p.free (B.retention.free i)
  ordinaryPosition : ∀ i, G.retention.ordinary i=p.ordinary (B.retention.ordinary i)
  slots : ∀ i, G.retention.slot i = p.slot (B.retention.slot i)
  matched : ∃ (g : Retention V (G.stage B.changes.length)) (sub : ℕ → ℕ),
    g.Starts sub ∧ HEq g.node p.node ∧ HEq g.free p.free ∧
    ∀ j : Fin (I.d+1), (g.slot (Fin.castLE (Nat.succ_le_succ B.earlier.d_le) j)).val = (p.slot j).val
  aligned : ∀ v : ℕ → ℕ, t = I.indexAt V B.earlier ∘ v → I.AnchorsKeptAlong V B.earlier v
  start : p.Starts t
  initialClock : ∃ v : ℕ → ℕ, StrictMono v ∧ t=I.indexAt V B.earlier ∘ v
  references : References B refs
  shapes : List.Forall₂ (Shape.extended p.node p.free) B.shape
    ((G.changes.take B.changes.length).filterMap Change.shape)

variable {C : Segment center.physical U Z} {L : Layout C e center.count}
  {R : LiftRequest Y K L} {u : StageWidth U} {plan : List (PendingStep I.m I.k)}

/-- The lower call on the zero section has exactly the inserted
references, width, and ordered list which the fixed ambient prefix
prescribes. The old scalar names are matched by position. -/
structure AdmittedThicknessLift (R : LiftRequest Y K L)
    (matched : AdmittedThicknessPrefix B A₀ G p t w data refs pw) (i : Fin (X.d+1))
    (u : StageWidth U) (plan : List (PendingStep I.m I.k)) (tolerance : ℕ) : Prop where
  centerRead : Endpoint.RegularCenterRead Y center.physical (A₀.outputSlot i matched.physical.slots).val
    center.slot center.multiple R.center
  passive : R.retention.Passive
  insertion : R.retention.sameInsertion G.retention
  alignment : ∀ j : Fin (X.d+1),
    (G.retention.slot j).val = (R.retention.slot (A₀.outputSlot j matched.physical.slots)).val
  physicalMap : R.retention.AlongFree (fun x => G.input x=A₀.input (R.retention.project x))
  ambientWidth : EqOn (R.width.current K) (w.current J ∘ G.atStart) K.field.core.realDomain
  centerWidth : EqOn (u.current U) (R.width.current K ∘ K.inputAt U R.augmented.2.2.2.1) U.field.core.realDomain
  small : ∀ N : ℕ, ∀ᶠ j in atTop, |R.physicalWidth j| ≤ (R.width.current K (K.anchors.point j))^N
  mode : ∃ (d l : ℕ) (c : Space l) (floor : ThicknessFloor d l K.m K.k),
    R.mode=.thickness c 0 floor ∧ HEq floor.width.exponent w.exponent
  power : R.mode.power=tolerance+3
  recordPosition : ∀ j, R.liftSlots L.records j=Fin.cast (congrArg₂ Nat.add matched.dimension G.sameFree) (p.position (refs j))
  pending : ∃ lowerPlan : List (PendingStep I.m I.k),
    plan=.thickness :: .reorder 0 :: lowerPlan.map PendingStep.underThickness ∧
    List.Forall₂ (PendingStep.permits p w) lowerPlan
      (C.shape.map (cast (congrArg₂ Shape (R.augmented.2.2.2.1.current.choose.trans G.sameFlag.symm)
        (R.augmented.2.1.symm.trans G.sameFree.symm))))

variable {S : Segment Y K E} {M : Layout S e center.count}
  {q : Retention center.augmented U} {s : ℕ → ℕ}
  {fixed : PrefixData U} {profile : PrefixData K} {N : ℕ → ℕ}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected correction is the prescribed measured higher
thickness member, at the same fixed profile for every requested
accuracy. -/
theorem AdmittedThicknessPrefix.selected_member {st : ℕ} (calculus : Packages.FormulaPacketClosure source)
    (matched : AdmittedThicknessPrefix B A₀ G p t w data refs pw)
    (geometry : AdmittedThicknessLift R matched i u plan tolerance)
    (lowerReg : u.Regular U)
    (lower : MeasuredMember center.slot center.block center.pending center.references q s u
       ((tolerance+3)*(2*center.multiple)) (max order 2+1) (2*(4*precision)) fixed C L st)
    (lowerError : L.RecordError (C.hitScale (u.current U ∘ U.anchors.point))
      (fun a j => U.anchors.point (U.indexAt Z C.earlier a) (L.records j)) (2*(4*precision)))
    (largeLower : max 1 (fixed.powers 0).availableSource < 2*(4*precision))
    (largeReplay : ((fixed.weakenWidth 2).powers fixed.shape.length).tangentSource < 2*(4*precision))
    (loss : 4*accuracy + ((fixed.weakenWidth 2).powers fixed.shape.length).record 1 +
      ((fixed.weakenWidth 2).powers fixed.shape.length).inverseDerivative 1 +
      (profile.powers profile.shape.length).inverseDerivative 1 ≤ 4*precision)
    (one : 1≤order) (large : pw<precision) (enough : accuracy≤precision)
    (member : R.FixedThicknessSelection S M (fixed.weakenWidth 2) profile N order (2*(4*precision)) (2*(4*precision)))
    (reading : R.ThicknessOrdinaryReadings S (liftRadius ((fixed.weakenWidth 2).powers (fixed.weakenWidth 2).shape.length).smallerScale) 1)
    (records : M.records=R.liftSlots L.records) (extra : M.exogenous=R.liftSlots L.exogenous)
    (recordOrder : List.ofFn M.records=profile.recordOrder profile.shape.length)
    (exoOrder : List.ofFn M.exogenous=profile.exogenousOrder profile.shape.length)
    (stored : S.StoredStart)
    (margin : (profile.powers profile.shape.length).availableSource < (profile.powers profile.shape.length).inverseSource) :
    Reached source fun E' => ∃ (Q : Segment X J E') (L' : Layout Q e center.count),
      MeasuredMember i B plan refs p t w tolerance order accuracy
        ((G.compositeSchema data profile matched.dimension).withBoundaryPowers
          (Layout.compositeMeasuredPowers (measuredSuffixPowers fixed profile N) 4 order)) Q L' ∧
      List.Forall₂ (Shape.extended p.node p.free) B.shape
        ((Q.changes.take B.changes.length).filterMap Change.shape) ∧
      (∀ π, M.RoomAcrossAdded (S.hitScale R.ambientReferenceWidth) π →
        M.RecordsAcrossAdded (S.hitScale R.ambientReferenceWidth) π (4 * accuracy) →
        L'.RoomAcrossAdded (Q.hitScale (w.current J ∘ J.anchors.point)) (4 * π) ∧
        L'.RecordsAcrossAdded (Q.hitScale (w.current J ∘ J.anchors.point)) (4 * π) accuracy) ∧
      (E.history.chain.cutsKeepSlices →
        RoomIn E'.anchors.point (fun _ => 1) 0 (frozenSlice E'.oldFree E'.anchors.point) E'.field.core.realDomain) := by
  obtain ⟨d,l,c,floor,mode,exponent⟩ := geometry.mode
  have fresh : R.mode.fresh=1 := by rw [mode]; rfl
  obtain ⟨lowerRegular,_,_,_,_,lowerField,_,_,_⟩ := id lower
  have chron := member.2.2.2.2.2.1
  have retain := chron.1
  have pass : S.retention.Passive := retain.symm ▸ geometry.passive
  have ins : S.retention.sameInsertion G.retention := retain.symm ▸ geometry.insertion
  have added := G.replayed_addedTrace S matched.free pass ins matched.structural matched.keepOrd
  have maps : S.retention.AlongFree (fun x => G.input x=A₀.input (S.retention.project x)) := by
    rw [retain]
    exact geometry.physicalMap
  have field : ∀ x ∈ Z.field.core.realDomain, 0<u.current U (C.atStart x) ∧
      |(Z.slots (C.outputSlot center.slot lowerRegular.1.slots)).value x| ≤
        (u.current U (C.atStart x))^(R.mode.power*(2*center.multiple)) := by
    simpa only [geometry.power] using lowerField
  have slotAlignment (j : Fin (X.d+1)) :
      (G.retention.slot j).val = (S.retention.slot (A₀.outputSlot j matched.physical.slots)).val := by
    rw [retain]
    exact geometry.alignment j
  have units := (member.1.common_scale calculus).2
  obtain ⟨_,_,_,beforeShape,_⟩ := chron.thickness_shape mode
  have activeBefore : 0 < S.shape.length := by rw [beforeShape]; simp
  obtain ⟨v,hv,O,F₀,cut,points,_,hits,pending,valid,map,time,field',keepRoom⟩ :=
    reading.composite_field_product calculus member.2.1.1.1 member.2.2.2.2.2.2.2
      matched.physical matched.plain matched.active matched.valid added maps (A₀.composite_clock_eventually G S)
      ins slotAlignment geometry.centerRead lowerRegular.1 geometry.ambientWidth geometry.centerWidth mode
      geometry.power geometry.small field
  obtain ⟨M',full,perm,recs,exos,_,_,_,_⟩ := member.selected_product hv cut points calculus stored activeBefore
    recordOrder exoOrder margin (fun p => keepRoom S.oldFree (S.hitScale R.ambientReferenceWidth) p
      (units.mono fun _ h => ⟨h.1.le,h.2⟩))
  let E' := (E.selectedCut hv cut points).endpoint
  let S' := S.extend (E.readingSegment hv cut points)
  let Q := G.extend S'.suffix
  have chron' := full.2.2.2.2.2.1
  have retain' : S'.retention=R.retention := chron'.1
  have pass' : S'.retention.Passive := retain'.symm ▸ geometry.passive
  have ins' : S'.retention.sameInsertion G.retention := retain'.symm ▸ geometry.insertion
  obtain ⟨lowerPlan,planEq,paired⟩ := geometry.pending
  have permitted := chron'.permits_outer_thickness mode exponent
    (R.augmented.2.2.2.1.current.choose.trans G.sameFlag.symm) (R.augmented.2.1.symm.trans G.sameFree.symm)
    G.sameFlag.symm G.sameFree.symm paired
  rw [← planEq] at permitted
  obtain ⟨g,sub,starts,gn,gf,gSlot⟩ := matched.matched
  have keeps := Segment.keepsActive_of_matched_prefix B G S' matched.quiet matched.clock matched.node matched.freePosition
    matched.ordinaryPosition matched.slots g sub starts gn gf gSlot permitted pending geometry.ambientWidth
  obtain ⟨_,_,_,shape,_⟩ := chron'.thickness_shape mode
  have active : 0<S'.shape.length := by rw [shape]; simp
  obtain ⟨back,backRead,backBound⟩ := matched.back
  obtain ⟨clock,strict,timeEq⟩ := matched.initialClock
  have ⟨layout,result,layoutPerm,layoutRecord,widths⟩ := measured_member_of_selected_thickness (S := S') (M := M') calculus matched.dimension matched.ordinary matched.free
    pass' ins' matched.structural matched.keepOrd matched.keep matched.regular matched.kept matched.agrees matched.generators
    matched.physical matched.plain time map hits back backRead backBound one matched.power large enough matched.room
    lowerReg lower lowerError largeLower largeReplay loss full (recs.trans records) (exos.trans extra)
    ((congrArg (fun f : Fin center.count ↪ Fin (K.n+K.k) => List.ofFn f) recs).trans recordOrder) ((congrArg (fun f : Fin e ↪ Fin (K.n+K.k) => List.ofFn f) exos).trans exoOrder)
    (fun j => (congrArg (fun f : Fin center.count ↪ Fin (K.n+K.k) => f j) (recs.trans records)).trans (geometry.recordPosition j))
    active fresh geometry.ambientWidth geometry.centerWidth geometry.small valid keeps matched.aligned
    matched.start clock strict timeEq matched.references field'
  have first : List.Forall₂ (Shape.extended p.node p.free) B.shape
      (((G.extend S'.suffix).changes.take B.changes.length).filterMap Change.shape) := by
    rw [Segment.extend_changes,List.take_append_of_le_length (matched.quiet.1.trans matched.quiet.2.1)]
    exact matched.shapes
  apply E'.reached
  refine ⟨Q,layout,result,first,?_,?_⟩
  · intro π room bound
    obtain ⟨room', bound'⟩ := M.selected_product_across hv cut points member.2.1.1.1 perm recs
      (units.mono fun _ h => h.1) room bound
      (keepRoom (fun j => S.oldFree (Y.oldFree j)) (S.hitScale R.ambientReferenceWidth) π
        (units.mono fun _ h => ⟨h.1.le,h.2⟩))
    obtain ⟨room'', bound''⟩ := Layout.across_of_regular_prefix matched.ordinary matched.free
      layoutPerm layoutRecord map full.2.1.1.1 hits room' bound'
    exact layout.across_weaken_width (widths.mono fun _ h => ⟨h.1,h.2.2⟩) room'' bound''
  · intro cuts
    have kept := E.selectedCut_keepsSlices_of_rooms hv cut points keepRoom cuts
    obtain ⟨c,hc,room⟩ := E'.room_frozen_root kept strictMono_id
      (ρ := fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
    exact ⟨c,hc,by simpa only [region,Function.comp_id,one_pow] using room⟩

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The order of all power choices is preserved. The higher request
chooses its lower precision only after the two profiles and trial
powers are fixed. -/
theorem AdmittedThicknessPrefix.measured_family {st : ℕ → ℕ} (calculus : Packages.FormulaPacketClosure source)
    (matched : AdmittedThicknessPrefix B A₀ G p t w data refs pw)
    (E : ℕ → Endpoint source) (C : ∀ a, Segment center.physical U (E a))
    (L : ∀ a, Layout (C a) e center.count) (R : ∀ a, LiftRequest Y K (L a))
    (geometry : ∀ a, AdmittedThicknessLift (R a) matched i u plan tolerance)
    (lowerReg : u.Regular U)
    (largeBase : max 1 (fixed.powers 0).availableSource < 2*(4*base))
    (lower : ∀ a, MeasuredMember center.slot center.block center.pending center.references q s u
       ((tolerance+3)*(2*center.multiple)) (max order 2+1) (2*(4*(a+base))) fixed (C a) (L a) (st a))
    (lowerError : ∀ a, (L a).RecordError ((C a).hitScale (u.current U ∘ U.anchors.point))
      (fun b j => U.anchors.point (U.indexAt (E a) (C a).earlier b) ((L a).records j)) (2*(4*(a+base))))
    (sameMode : ∀ a, (R a).mode=(R 0).mode)
    (sameWidth : ∀ a, (R a).width=(R 0).width)
    (sameRetention : ∀ a, (R a).retention=(R 0).retention)
    (one : 1≤order) :
    ∃ D : PrefixData J, ∀ accuracy : ℕ,
      Reached source fun Z => ∃ (Q : Segment X J Z) (M : Layout Q e center.count),
        MeasuredMember i B plan refs p t w tolerance order accuracy D Q M ∧
        List.Forall₂ (Shape.extended p.node p.free) B.shape
          ((Q.changes.take B.changes.length).filterMap Change.shape) := by
  let accuracies (a : ℕ) := 2*(4*(a+base))
  have large (a : ℕ) : max 1 (fixed.powers 0).availableSource < accuracies a := by
    dsimp [accuracies]; omega
  have exo (a : ℕ) : (L a).ExogenousAnchorsKept := by
    obtain ⟨_,_,_,_,_,_,_,h,_⟩ := lower a
    exact h
  have thick : (R 0).mode.fresh=1 := by
    obtain ⟨_,_,_,_,mode,_⟩ := (geometry 0).mode
    rw [mode]; rfl
  have calibrated (a : ℕ) : (R a).Calibrated := by
    obtain ⟨_,_,_,_,mode,_⟩ := (geometry a).mode
    exact ((R a).calibrated_of_lower_start calculus lowerReg (lower a) (lowerError a) (exo a)
      (large a) (geometry a).centerWidth mode (geometry a).small).1
  have controlled (a : ℕ) : (L a).Regular ∧
      (L a).Controlled (fixed.weakenWidth 2) (R a).centerClockWidth (max order 2+1) none := by
    obtain ⟨ok,control⟩ := (lower a).controlled_unmeasured
    have err := (R a).reference_width_error_of_accurate_member_of_start calculus lowerReg (geometry a).centerWidth (lower a)
      (lowerError a) (exo a) (large a)
    exact ⟨ok,(R a).controlled_at_corrected_width calculus u lowerReg control err⟩
  obtain ⟨profile,N,trial,margin,produce⟩ := fixed_thickness_correction_with_orders calculus E C L R order
    (fixed.weakenWidth 2) thick sameMode sameWidth sameRetention controlled calibrated
  let D := (G.compositeSchema data profile matched.dimension).withBoundaryPowers
    (Layout.compositeMeasuredPowers (measuredSuffixPowers fixed profile N) 4 order)
  refine ⟨D,fun accuracy => ?_⟩
  let old := (fixed.weakenWidth 2).powers fixed.shape.length
  let new := profile.powers profile.shape.length
  let a := accuracy+old.tangentSource+old.record 1+old.inverseDerivative 1+new.inverseDerivative 1+pw+1
  let precision := a+base
  have replay : old.tangentSource<2*(4*precision) := by dsimp [precision,a]; omega
  have loss : 4*accuracy+old.record 1+old.inverseDerivative 1+new.inverseDerivative 1≤4*precision := by
    dsimp [precision,a]; omega
  have big : pw<precision := by dsimp [precision,a]; omega
  have enough : accuracy≤precision := by dsimp [precision,a]; omega
  apply Reached.elim (produce a (2*(4*precision)) (2*(4*precision)) 1 le_rfl)
  intro Z hZ
  obtain ⟨S,M,member,read,recs,exos,saved,records,extras⟩ := hZ
  apply Reached.elim (matched.selected_member calculus (geometry a) lowerReg (lower a) (lowerError a) (large a)
    replay loss one big enough member.selection read recs exos records extras saved margin)
  rintro E' ⟨Q, layout, h, first, _, _⟩
  exact E'.reached _ ⟨Q, layout, h, first⟩

#print axioms AdmittedThicknessPrefix.selected_member
#print axioms AdmittedThicknessPrefix.measured_family

end Hilbert16.CleanRoom
