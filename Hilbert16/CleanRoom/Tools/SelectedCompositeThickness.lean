import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonEnd
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ChronologicalThicknessShape
import Hilbert16.CleanRoom.Tools.CompositeFieldCut
import Hilbert16.CleanRoom.Tools.CorrectedThicknessField
import Hilbert16.CleanRoom.Tools.FixedThicknessCorrection
import Hilbert16.CleanRoom.Tools.PendingLiftedShapes
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.SelectedPendingFloor
import Hilbert16.CleanRoom.Tools.SelectedThicknessMember
import Hilbert16.CleanRoom.Tools.StoredCenterRead
import Hilbert16.CleanRoom.Tools.ThicknessOrdinaryReadings
import Hilbert16.CleanRoom.Tools.ThicknessPendingOpening
import Hilbert16.CleanRoom.TrackedRegime
/-! # The common selected corrected thickness on the composed chart

The actual differentiated lower calculation gives the field estimate
on every regime of the corrected upper chart. Impose this estimate
and the exact physical input map by one product restriction. The
restriction preserves every already prescribed radius and the
entire corrected member, including the first pending thickness.
Source: `05-elimination.tex:636–685,870–909,931–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r order precision accuracy tolerance pw l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y Z J K I D E : Endpoint source} {B : Segment X X Y} {G : Segment X J K}
  {C : Segment Z I D} {L : Layout C e r} {R : LiftRequest Y K L}
  {S : Segment Y K E} {M : Layout S e r} {fixed : PrefixData I} {profile : PrefixData K}
  {N trial : ℕ → ℕ} {w : StageWidth J} {u : StageWidth I} {i : Fin (X.d+1)} {j : Fin (Z.d+1)}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Cut the actual selected thickness to a product where the field bound
holds and the source rooms are preserved. -/
theorem ThicknessOrdinaryReadings.composite_field_product (calculus : Packages.FormulaPacketClosure source)
    (readings : R.ThicknessOrdinaryReadings S pw 1)
    (hits : S.Hits)
    (valid : ∀ j c, S.changes[j]? = some c → S.validChange j c)
    (physical : B.Hits) (plain : B.Plain) (active : 0 < G.shape.length)
    (first : ∀ a c, G.changes[a]?=some c → G.validChange a c)
    (added : ∀ q ∉ range S.retention.position, ∃ l ∉ range G.retention.position,
      Change.preserves G.changes (InputPlace.ofIndex l) (InputPlace.ofIndex q))
    (maps : S.retention.AlongFree (fun x => G.input x = B.input (S.retention.project x)))
    (clock : ∀ᶠ a in atTop, (G.extend S.suffix).index a = (B.index ∘ S.index) a)
    (ins : S.retention.sameInsertion G.retention)
    (slots : ∀ i, (G.retention.slot i).val = (S.retention.slot (B.outputSlot i physical.slots)).val)
    (center : Endpoint.RegularCenterRead Y Z (B.outputSlot i physical.slots).val j l R.center)
    (lowerHits : C.Hits)
    (globalWidth : EqOn (R.width.current K) (w.current J ∘ G.atStart) K.field.core.realDomain)
    (centerWidth : EqOn (u.current I) (R.width.current K ∘ K.inputAt I R.augmented.2.2.2.1) I.field.core.realDomain)
    {d q : ℕ} {c : Space q} {floor : ThicknessFloor d q K.m K.k}
    (mode : R.mode = .thickness c 0 floor)
    (power : R.mode.power=tolerance+3)
    (small : ∀ N : ℕ, ∀ᶠ a in atTop, |R.physicalWidth a| ≤ (R.width.current K (K.anchors.point a))^N)
    (field : ∀ x ∈ D.field.core.realDomain,
      0<u.current I (C.atStart x) ∧ |(D.slots (C.outputSlot j lowerHits.slots)).value x| ≤
        (u.current I (C.atStart x))^(R.mode.power*(2*l))) :
    ∃ (s : ℕ → ℕ) (ht : StrictMono s) (O : Set (Space E.n)) (F₀ : Set (Space E.k))
      (cut : Stage.cuttable E.slots O F₀) (points : ∀ a, E.anchors.point (s a) ∈ productSet O F₀),
      let T := E.readingSegment ht cut points
      let E' := (E.selectedCut ht cut points).endpoint
      let S' := S.extend T
      let Q := G.extend S'.suffix
      ∃ (_local : S'.Hits) (global : Q.Hits),
        PendingFloor S' R.width 0 ∧
        (∀ a c, Q.changes[a]?=some c → Q.validChange a c) ∧
        (∀ x ∈ E'.field.core.realDomain, Q.input x=B.input (S'.input x)) ∧ Q.index=B.index ∘ S'.index ∧
        (∀ x ∈ E'.field.core.realDomain, let ρ := w.current J (Q.atStart x)
          0<ρ ∧ |(E'.slots (Q.outputSlot i global.slots)).value x| ≤ ρ^tolerance) ∧
        ∀ {k' : ℕ} (f : Fin k' → Fin E.k) (ρ : ℕ → ℝ) (q : ℕ),
          (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
          RoomIn E.anchors.point ρ q (frozenSlice f E.anchors.point) E.field.core.realDomain →
          RoomIn E.anchors.point ρ q (frozenSlice f E.anchors.point) (productSet O F₀) := by
  have pending : PendingFloor S R.width 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,selected,_⟩ := readings
    exact selected.2.1.pending_opening calculus mode small
  have coarse (W : PacketRegimeWitness E.field.core) : ∀ᶠ a in atTop,
      let ρ := w.current J ((G.extend S.suffix).atStart (W.point a))
      0<ρ ∧ |(E.slots (S.outputSlot (B.outputSlot i physical.slots) hits.slots)).value (W.point a)| ≤ ρ^tolerance := by
    filter_upwards [readings.coarse_field_on_regime_of_regular_read calculus center lowerHits hits u centerWidth power field W] with a ha
    have read := globalWidth (S.earlier.inside _ (W.admissible a))
    change R.width.current K (S.atStart (W.point a)) = w.current J (G.atStart (S.atStart (W.point a))) at read
    change 0<w.current J ((G.extend S.suffix).atStart (W.point a)) ∧ _
    rw [Segment.extend_atStart,Function.comp_apply]
    change 0<w.current J (G.atStart (S.atStart (W.point a))) ∧
      |(E.slots (S.outputSlot (B.outputSlot i physical.slots) hits.slots)).value (W.point a)| ≤
        (w.current J (G.atStart (S.atStart (W.point a))))^tolerance
    rw [← read]
    exact ha
  obtain ⟨s,ht,O,F₀,cut,points,localHits,global,localValid,globalValid,map,time,field',room⟩ :=
    Segment.composite_field_cut B G S physical hits plain active first valid added maps clock ins slots w i tolerance coarse
  exact ⟨s,ht,O,F₀,cut,points,localHits,global,
    pending.extend_quiet (E.readingSegment ht cut points) rfl,globalValid,map,time,field',room⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected common product yields an actual full corrected
member of the fixed lifted family and the whole-history field bound. -/
theorem ThicknessOrdinaryReadings.selected_composite_of_regular_read (calculus : Packages.FormulaPacketClosure source)
    (readings : R.ThicknessOrdinaryReadings S pw 1)
    (member : FixedThicknessMember R S M fixed profile N trial order precision accuracy)
    (physical : B.Hits) (plain : B.Plain) (active : 0 < G.shape.length)
    (first : ∀ a c, G.changes[a]?=some c → G.validChange a c)
    (added : ∀ q ∉ range S.retention.position, ∃ l ∉ range G.retention.position,
      Change.preserves G.changes (InputPlace.ofIndex l) (InputPlace.ofIndex q))
    (maps : S.retention.AlongFree (fun x => G.input x = B.input (S.retention.project x)))
    (clock : ∀ᶠ a in atTop, (G.extend S.suffix).index a = (B.index ∘ S.index) a)
    (ins : S.retention.sameInsertion G.retention)
    (slots : ∀ i, (G.retention.slot i).val = (S.retention.slot (B.outputSlot i physical.slots)).val)
    (stored : S.StoredStart)
    (records : List.ofFn M.records = profile.recordOrder profile.shape.length)
    (exogenous : List.ofFn M.exogenous = profile.exogenousOrder profile.shape.length)
    (margin : (profile.powers profile.shape.length).availableSource < (profile.powers profile.shape.length).inverseSource)
    (center : Endpoint.RegularCenterRead Y Z (B.outputSlot i physical.slots).val j l R.center)
    (lowerHits : C.Hits)
    (globalWidth : EqOn (R.width.current K) (w.current J ∘ G.atStart) K.field.core.realDomain)
    (centerWidth : EqOn (u.current I) (R.width.current K ∘ K.inputAt I R.augmented.2.2.2.1) I.field.core.realDomain)
    {d q : ℕ} {c : Space q} {floor : ThicknessFloor d q K.m K.k}
    (mode : R.mode = .thickness c 0 floor)
    (power : R.mode.power=tolerance+3)
    (small : ∀ N : ℕ, ∀ᶠ a in atTop, |R.physicalWidth a| ≤ (R.width.current K (K.anchors.point a))^N)
    (field : ∀ x ∈ D.field.core.realDomain,
      0<u.current I (C.atStart x) ∧ |(D.slots (C.outputSlot j lowerHits.slots)).value x| ≤
        (u.current I (C.atStart x))^(R.mode.power*(2*l))) :
    ∃ (s : ℕ → ℕ) (ht : StrictMono s) (O : Set (Space E.n)) (F₀ : Set (Space E.k))
      (cut : Stage.cuttable E.slots O F₀) (points : ∀ a, E.anchors.point (s a) ∈ productSet O F₀),
      let T := E.readingSegment ht cut points
      let E' := (E.selectedCut ht cut points).endpoint
      let S' := S.extend T
      let Q := G.extend S'.suffix
      ∃ (M' : Layout S' e r) (global : Q.Hits),
        FixedThicknessMember R S' M' fixed profile N trial order precision accuracy ∧
        M'.perm=M.perm ∧ M'.records=M.records ∧ M'.exogenous=M.exogenous ∧ S'.StoredStart ∧
        PendingFloor S' R.width 0 ∧
        (∀ a c, Q.changes[a]?=some c → Q.validChange a c) ∧
        (∀ x ∈ E'.field.core.realDomain, Q.input x=B.input (S'.input x)) ∧ Q.index=B.index ∘ S'.index ∧
        (∀ x ∈ E'.field.core.realDomain, let ρ := w.current J (Q.atStart x)
          0<ρ ∧ |(E'.slots (Q.outputSlot i global.slots)).value x| ≤ ρ^tolerance) ∧
        ∀ {k' : ℕ} (f : Fin k' → Fin E.k) (ρ : ℕ → ℝ) (q : ℕ),
          (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
          RoomIn E.anchors.point ρ q (frozenSlice f E.anchors.point) E.field.core.realDomain →
          RoomIn E.anchors.point ρ q (frozenSlice f E.anchors.point) (productSet O F₀) := by
  have hits := member.2.1.1.1
  have valid := member.2.2.2.2.2.2.2.2.2
  have chron := member.2.2.2.2.2.2.1.1
  obtain ⟨_,tail,_,shape,_⟩ := chron.thickness_shape mode
  have activeS : 0<S.shape.length := by rw [shape]; simp
  obtain ⟨s,ht,O,F₀,cut,points,_,global,pending,validGlobal,map,time,field',room⟩ :=
    readings.composite_field_product calculus hits valid physical plain active first added maps clock ins slots
      center lowerHits globalWidth centerWidth mode power small field
  have units : ∀ᶠ i in atTop, 0≤S.hitScale R.ambientReferenceWidth i ∧ S.hitScale R.ambientReferenceWidth i≤1 :=
    (member.1.common_scale calculus).2.mono fun _ h => ⟨h.1.le,h.2⟩
  obtain ⟨M',full,perm,recs,exos,saved,_,_,_⟩ := member.selected_product ht cut points calculus stored activeS records exogenous margin
    (fun p h => room S.oldFree (S.hitScale R.ambientReferenceWidth) p units h)
  exact ⟨s,ht,O,F₀,cut,points,M',global,full,perm,recs,exos,saved,
    pending,validGlobal,map,time,field',room⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected common product yields an actual full corrected
member of the fixed lifted family and the whole-history field bound. -/
theorem ThicknessOrdinaryReadings.selected_composite (calculus : Packages.FormulaPacketClosure source)
    (readings : R.ThicknessOrdinaryReadings S pw 1)
    (member : FixedThicknessMember R S M fixed profile N trial order precision accuracy)
    (physical : B.Hits) (plain : B.Plain) (active : 0 < G.shape.length)
    (first : ∀ a c, G.changes[a]?=some c → G.validChange a c)
    (added : ∀ q ∉ range S.retention.position, ∃ l ∉ range G.retention.position,
      Change.preserves G.changes (InputPlace.ofIndex l) (InputPlace.ofIndex q))
    (maps : S.retention.AlongFree (fun x => G.input x = B.input (S.retention.project x)))
    (clock : ∀ᶠ a in atTop, (G.extend S.suffix).index a = (B.index ∘ S.index) a)
    (ins : S.retention.sameInsertion G.retention)
    (slots : ∀ i, (G.retention.slot i).val = (S.retention.slot (B.outputSlot i physical.slots)).val)
    (stored : S.StoredStart)
    (records : List.ofFn M.records = profile.recordOrder profile.shape.length)
    (exogenous : List.ofFn M.exogenous = profile.exogenousOrder profile.shape.length)
    (margin : (profile.powers profile.shape.length).availableSource < (profile.powers profile.shape.length).inverseSource)
    (center : Y.DerivativeCenter Z (B.outputSlot i physical.slots).val j l)
    (lowerHits : C.Hits)
    (globalWidth : EqOn (R.width.current K) (w.current J ∘ G.atStart) K.field.core.realDomain)
    (centerWidth : EqOn (u.current I) (R.width.current K ∘ K.inputAt I R.augmented.2.2.2.1) I.field.core.realDomain)
    {d q : ℕ} {c : Space q} {floor : ThicknessFloor d q K.m K.k}
    (mode : R.mode = .thickness c 0 floor)
    (power : R.mode.power=tolerance+3)
    (small : ∀ N : ℕ, ∀ᶠ a in atTop, |R.physicalWidth a| ≤ (R.width.current K (K.anchors.point a))^N)
    (field : ∀ x ∈ D.field.core.realDomain,
      0<u.current I (C.atStart x) ∧ |(D.slots (C.outputSlot j lowerHits.slots)).value x| ≤
        (u.current I (C.atStart x))^(R.mode.power*(2*l))) :
    ∃ (s : ℕ → ℕ) (ht : StrictMono s) (O : Set (Space E.n)) (F₀ : Set (Space E.k))
      (cut : Stage.cuttable E.slots O F₀) (points : ∀ a, E.anchors.point (s a) ∈ productSet O F₀),
      let T := E.readingSegment ht cut points
      let E' := (E.selectedCut ht cut points).endpoint
      let S' := S.extend T
      let Q := G.extend S'.suffix
      ∃ (M' : Layout S' e r) (global : Q.Hits),
        FixedThicknessMember R S' M' fixed profile N trial order precision accuracy ∧
        M'.perm=M.perm ∧ M'.records=M.records ∧ M'.exogenous=M.exogenous ∧ S'.StoredStart ∧
        PendingFloor S' R.width 0 ∧
        (∀ a c, Q.changes[a]?=some c → Q.validChange a c) ∧
        (∀ x ∈ E'.field.core.realDomain, Q.input x=B.input (S'.input x)) ∧ Q.index=B.index ∘ S'.index ∧
        (∀ x ∈ E'.field.core.realDomain, let ρ := w.current J (Q.atStart x)
          0<ρ ∧ |(E'.slots (Q.outputSlot i global.slots)).value x| ≤ ρ^tolerance) ∧
        ∀ {k' : ℕ} (f : Fin k' → Fin E.k) (ρ : ℕ → ℝ) (q : ℕ),
          (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
          RoomIn E.anchors.point ρ q (frozenSlice f E.anchors.point) E.field.core.realDomain →
          RoomIn E.anchors.point ρ q (frozenSlice f E.anchors.point) (productSet O F₀) :=
  ThicknessOrdinaryReadings.selected_composite_of_regular_read calculus readings member physical plain active
    first added maps clock ins slots stored records exogenous margin (center.regular_read R.center) lowerHits
    globalWidth centerWidth mode power small field

#print axioms ThicknessOrdinaryReadings.composite_field_product
#print axioms ThicknessOrdinaryReadings.selected_composite_of_regular_read

#print axioms ThicknessOrdinaryReadings.selected_composite

end Hilbert16.CleanRoom.LiftRequest
