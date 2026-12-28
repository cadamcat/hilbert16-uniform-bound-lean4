import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootInsertion
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.CompletedAddedReferences
import Hilbert16.CleanRoom.Tools.CompletedAnchorRecovery
import Hilbert16.CleanRoom.Tools.CompletedCalibratedReference
import Hilbert16.CleanRoom.Tools.CompletedReferenceRetest
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.MatchedFloorRestriction
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.PreparedThicknessData
import Hilbert16.CleanRoom.Tools.PreparedThicknessReadings
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RegularContinuationReceipt
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SelectedAddedReferences
import Hilbert16.CleanRoom.Tools.SelectedCompletedRetest
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedReferenceRoom
import Hilbert16.CleanRoom.Tools.SelectedSimpleThickness
import Hilbert16.CleanRoom.Tools.SingleThicknessAssembly
import Hilbert16.CleanRoom.Tools.TypedReferenceContinuation
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The compatible initial realization of one regular thickness

Retest the completed ordinary block on the permitted reference
primitive. Its exact old and added hits identify the matching
ancestor. A single initial selection replays the whole history on
that completed clock, retaining both power rooms before the choice
of a regular multiplier. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:636–685,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open FloorPlan
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem selected_chart_of_matched_reference (R : FloorPlan X) (B : Segment X X W)
    (plain : B.Plain) (hits : B.Hits) (lim : Tendsto R.value atTop (𝓝 0))
    (allowed : R.Permitted B [])
    (replay : ∀ (J : Endpoint source) (g : Retention W.first J), RetestAlong W J g)
    (recover : ∀ (K : Endpoint source) (p : Retention W K) (s : ℕ → ℕ),
      p.chronological s → (∃ (g : Retention W.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) →
      K.k = R.extension.freeCount → K.n-W.n = R.extension.ordinaryCount-X.n →
      ∃ (J : Endpoint source) (C : Segment X J K),
        C.retention.chronological C.clock ∧ p.sameInsertion C.retention ∧
        J.path.length + W.path.length = K.path.length + X.path.length ∧
        J.AnchorsKept K C.earlier ∧ J.n = K.n ∧
        (∀ j, Change.preserves C.changes (.free j) (.free j)) ∧
        (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
        ∀ᶠ a in atTop, C.clock (J.indexAt K C.earlier a) = B.index (s a)) :
    R.OnChart fun J p t w => ∃ (v : ℕ → ℕ), StrictMono v ∧ t = B.index ∘ v ∧
      ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
        (frozenSlice p.free J.anchors.point) J.field.core.realDomain ∧
        RegularContinuationReceipt B p (w.current J ∘ J.anchors.point) := by
  obtain ⟨a,v,ha,hv,U,N,d,c,Z,D,H,g,s,size,prim,node,free,rows,t,ht,points,reached⟩ :=
    R.completed_reference_retest B plain hits lim allowed replay
  let S := R.restrictPlan a ha
  have selected : S.OnChart fun J p t w => ∃ (v : ℕ → ℕ), StrictMono v ∧ t = B.index ∘ v ∧
      ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
        (frozenSlice p.free J.anchors.point) J.field.core.realDomain ∧
        RegularContinuationReceipt B p (w.current J ∘ J.anchors.point) := by
    apply Reached.elim reached
    intro K hK
    obtain ⟨first,p,anchors,w,hw,same,chron,added,pw,hpw,room⟩ := hK
    have primitive : ∃ (q : Retention W.first K.first) (u : ℕ → ℕ), q.Primitive u ∧ p.sameInsertion q := by
      rw [first]
      exact ⟨g,s,prim,same⟩
    have freeCount : K.k = R.extension.freeCount := K.first_k.symm.trans (congrArg Endpoint.k first)
    have ordinaryCount : K.n-W.n = R.extension.ordinaryCount-X.n := same.2.2.2.symm.trans size
    obtain ⟨J,C,qchron,ins,aligned,kept,dimension,freeKeep,keep,clock⟩ :=
      recover K p anchors chron primitive freeCount ordinaryCount
    have now : ∀ᶠ i in atTop, anchors i = v (w i) := by
      filter_upwards [chron.1.2.2.1] with i time
      apply W.history.strict.injective
      change W.index (anchors i) = W.index (v (w i))
      exact time.symm.trans ((added i).1.trans (points (w i)).2.1)
    have read := C.passive_reference_reads_of_free kept ins.2.2.1 freeKeep keep
    obtain ⟨L,tail⟩ := eventually_atTop.mp (clock.and (now.and read))
    let b (i : ℕ) := i+L
    have hb : StrictMono b := fun _ _ hab => Nat.add_lt_add_right hab _
    have tail' (i : ℕ) := tail (b i) (Nat.le_add_left L i)
    obtain ⟨J',K',q',p',h,u,v',hu,hv',newFirst,initial,final,qn,qf,qo,pn,pf,po,qstart,qchron',pchron',insertion,
        primitive',align',kept',time⟩ := Retention.selected_completed_retest B.earlier C.earlier chron qchron ins aligned primitive kept b hb
    let r := w ∘ b ∘ u
    have hr : StrictMono r := hw.comp (hb.comp hu)
    have selectedClock : C.clock ∘ J.indexAt K C.earlier ∘ b ∘ u = S.extension.subsequence ∘ r := by
      funext i
      have read := tail' (u i)
      change C.clock (J.indexAt K C.earlier (b (u i))) = S.extension.subsequence (w (b (u i)))
      rw [read.1,read.2.1,(points (w (b (u i)))).1]
    rw [selectedClock] at qstart qchron'
    have vclock : S.extension.subsequence ∘ r = B.index ∘ (v ∘ r) := by
      funext i
      exact (points (r i)).1
    have dimI : J'.n = J.n := by
      obtain ⟨_,H,eq,_,_,_⟩ := initial
      exact (congrArg Endpoint.n eq).symm
    have freeI : J'.k = J.k := by
      obtain ⟨_,H,eq,_,_,_⟩ := initial
      exact (congrArg Endpoint.k eq).symm
    have freeK : K'.k = K.k := by
      obtain ⟨_,H,eq,_,_,_⟩ := final
      exact (congrArg Endpoint.k eq).symm
    have insQ : q'.sameInsertion g := ⟨same.1.trans (ins.1.symm.trans qn.symm),same.2.1.trans (ins.2.1.symm.trans qf.symm),
      prim.2.2.1,by rw [dimI,ins.2.2.2]; exact same.2.2.2⟩
    have base : J'.first = H.endpoint := h.first_eq.trans (newFirst.trans first)
    have added' : q'.KeepsAddedAt H.endpoint (t ∘ r) := by
      exact C.selected_added_references chron.2.1 ins B.sameFree dimension (b ∘ u) (t ∘ w) initial qo qf added
        (fun i => (tail' (u i)).2.2)
    have unit : ∀ᶠ i in atTop, 0 ≤ (S.value ∘ w) i ∧ (S.value ∘ w) i ≤ 1 := by
      have vanishes : Tendsto (S.value ∘ w) atTop (𝓝 0) :=
        ((lim.comp ha.tendsto_atTop).congr (fun q => (restrictPlan_value R a ha q).symm)).comp hw.tendsto_atTop
      filter_upwards [vanishes.eventually (gt_mem_nhds zero_lt_one)] with i small
      exact ⟨(S.positive _).le,small.le⟩
    have freeEq := Endpoint.freeMap_heq B.sameFree (freeI.trans C.sameFree) (qf.trans ins.2.1)
    have roomI : RoomIn J'.anchors.point (S.value ∘ r) pw
        (frozenSlice q'.free J'.anchors.point) J'.field.core.realDomain :=
      Endpoint.SelectedFields.reference_room B.sameFree.symm C.earlier initial (hb.comp hu) freeEq kept unit room
    have roomK := final.room (hb.comp hv') (Endpoint.freeMap_heq rfl freeK pf) room
    have roomTime : (S.value ∘ w) ∘ (b ∘ v') = S.value ∘ r ∘ J'.indexAt K' h := by
      funext i
      have eq := congrFun time i
      change S.value (w (b (v' i))) = S.value (w (b (u (J'.indexAt K' h i))))
      exact congrArg (fun z => S.value (w (b z))) eq.symm
    rw [roomTime] at roomK
    exact typed_reference_continuation B H B.earlier.first_eq g s size prim node free rows t r (v ∘ r)
      ht hr (hv.comp hr) vclock (fun i => (points i).2.2.1) (fun i => (points i).2.2.2)
      q' base insQ qchron' qstart added' p' (anchors ∘ b ∘ v') h align' pchron' insertion primitive' kept' pw hpw roomI roomK
  obtain ⟨Tag,d,Y,D,H,p,t,ht,node,free,ord,pts,scales,added,start,reg,width,family⟩ := selected
  have reg' : (R.widthAt d).Regular H.endpoint := by simpa only [S,restrictPlan_widthAt] using reg
  refine ⟨Tag,d,Y,D,H,p,a ∘ t,ha.comp ht,node,free,ord,pts,scales,added,start,reg',?_,?_⟩
  · filter_upwards [width] with i eq
    simpa only [S,restrictPlan_widthAt,Function.comp_apply] using eq.trans (restrictPlan_value R a ha (t i))
  · exact family

theorem selected_regular_chart_of_retest (R : FloorPlan X) (B : Segment X X W)
    (plain : B.Plain) (hits : B.Hits) (dim : W.n=X.n) (active : 0 < B.shape.length)
    (structural : ∀ c ∈ B.changes, c.Structural) (noAdjust : Instruction.adjust ∉ B.changes.flatMap Change.instructions)
    (lim : Tendsto R.value atTop (𝓝 0)) (allowed : R.Permitted B [])
    (replay : ∀ (J : Endpoint source) (g : Retention W.first J), RetestAlong W J g) :
    R.OnChart fun J p t w => ∃ (v : ℕ → ℕ), StrictMono v ∧ t = B.index ∘ v ∧
      ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
        (frozenSlice p.free J.anchors.point) J.field.core.realDomain ∧
        RegularContinuationReceipt B p (w.current J ∘ J.anchors.point) := by
  apply selected_chart_of_matched_reference R B plain hits lim allowed replay
  intro K p s chron primitive _ _
  obtain ⟨J,C,stage,ins,align,kept,dimension,structural',keep,clock⟩ :=
    B.completed_anchor_recovery plain hits dim structural active noAdjust p s chron primitive
  exact ⟨J,C,stage,ins,align,kept,dimension,Change.structural_preserves_free C.changes structural',keep,clock⟩

/-- A calibrated ordinary block with a passive independent residual
has the same fixed typed reference and the two common power rooms. -/
theorem selected_calibrated_chart_of_retest (R : FloorPlan X) (B : Segment X X W)
    (plain : B.Plain) (hits : B.Hits) (dim : W.n=X.n) (active : 0 < B.shape.length)
    (valid : ∀ j c, B.changes[j]? = some c → B.validChange j c) (one : R.OneResidual) (noAdjust : Instruction.adjust ∉ B.changes.flatMap Change.instructions)
    (lim : Tendsto R.value atTop (𝓝 0)) (allowed : R.Permitted B [])
    (replay : ∀ (J : Endpoint source) (g : Retention W.first J), RetestAlong W J g) :
    R.OnChart fun J p t w => ∃ (v : ℕ → ℕ), StrictMono v ∧ t = B.index ∘ v ∧
      ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
        (frozenSlice p.free J.anchors.point) J.field.core.realDomain ∧
        RegularContinuationReceipt B p (w.current J ∘ J.anchors.point) := by
  apply selected_chart_of_matched_reference R B plain hits lim allowed replay
  intro K p s chron primitive freeCount ordinaryCount
  have Wn : W.n ≤ K.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  have Xn : X.n ≤ R.extension.ordinaryCount := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding R.extension.retainedOrdinary
  have oldFree := B.sameFree
  change R.extension.ordinaryCount + R.extension.freeCount = X.n+X.k+1 at one
  have residual : K.n+K.k = W.n+W.k+1 := by omega
  exact B.completed_calibration_reference plain hits dim active valid noAdjust p s chron primitive residual

/-- The actual matched retest supplier suffices for the source-ordered
choice of a compatible chart in the single-thickness case. -/
theorem selected_regular_charts_of_retests
    (replay : ∀ (W J : Endpoint source) (g : Retention W.first J), RetestAlong W J g) :
    SelectedRegularCharts source := by
  intro retest room X W i δ B L prepared R ok allowed
  obtain ⟨block,dim,active,structural,_⟩ := prepared.1
  obtain ⟨plain,noAdjust,regular,_,_,_,_,_,_⟩ := block
  exact selected_regular_chart_of_retest R B plain regular.1 dim active structural noAdjust ok.1 allowed (replay W)

/-- The single-thickness case with the actual retained-history retest
and the two initial floor suppliers. -/
theorem simple_thickness_of_relative_retests (origin : RootCertificate P A)
    (insert : InsertFloor origin.prepared) (room : InitialRoom origin.prepared)
    (replay : ∀ (W J : Endpoint origin.prepared) (g : Retention W.first J), RetestAlong W J g) :
    SimpleThickness origin :=
  simple_thickness_of_selected_charts origin insert room (selected_regular_charts_of_retests replay)

#print axioms selected_calibrated_chart_of_retest
#print axioms selected_regular_chart_of_retest
#print axioms selected_regular_charts_of_retests
#print axioms simple_thickness_of_relative_retests

end Hilbert16.CleanRoom.InductionCases
