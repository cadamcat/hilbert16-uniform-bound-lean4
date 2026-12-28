import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CenterRecordAtInitial
import Hilbert16.CleanRoom.WidthScale
/-! # The initial power room about the selected measured references

The lower prefix invariant supplies a fixed power room about the
transported final hit at its initial chart. Full input accuracy
moves its center to the prescribed reference anchor inside the same
fixed-free slice without changing the source power.
Source: `05-elimination.tex:383–401,636–673,891–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e count : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V J E : Endpoint source} {i : Fin (X.d+1)}
  {B : Segment X I V} {refs : Fin count ↪ Fin (I.n+I.k)} {plan : List (PendingStep I.m I.k)}
  {p : Retention I J} {s : ℕ → ℕ} {w : StageWidth J}
  {D : PrefixData J} {C : Segment X J E} {L : Layout C e count} {M order accuracy st : ℕ}

/-- The selected reference has the same physical free inputs as the
actual transported hit. -/
theorem Segment.reference_in_hit_slice (hits : C.Hits) :
    ∀ᶠ a in atTop, J.anchors.point (J.indexAt E C.earlier a) ∈
      frozenSlice C.retention.free (C.atStart ∘ E.anchors.point) a := by
  filter_upwards [(Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually C.initial.project_anchors] with a start j
  have same := congrFun (start.trans (hits.exact_hit a).symm) (Fin.natAdd X.n j)
  change C.retention.project (J.anchors.point (J.indexAt E C.earlier a)) (Fin.natAdd X.n j) =
    C.retention.project (C.atStart (E.anchors.point a)) (Fin.natAdd X.n j) at same
  simpa only [Retention.project,Fin.append_right,Function.comp_apply] using same

set_option backward.isDefEq.respectTransparency false in
/-- The arbitrarily accurate lower family supplies a power room at
its actual selected initial reference as well as the corrected hit. -/
theorem MeasuredMember.reference_power_room_of_start (member : MeasuredMember i B plan refs p s w M order accuracy D C L st)
    (startError : L.RecordError (C.hitScale (w.current J ∘ J.anchors.point))
      (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) accuracy)
    (exogenous : L.ExogenousAnchorsKept)
    (regular : w.Regular J) (large : (D.powers 0).availableSource < accuracy) :
    let ρ := C.hitScale (w.current J ∘ J.anchors.point)
    let q := J.anchors.point ∘ J.indexAt E C.earlier
    let z := C.atStart ∘ E.anchors.point
    let pw := (D.powers 0).availableSource
    PowerMove q z ρ pw ∧ (∀ᶠ a in atTop, z a ∈ frozenSlice C.retention.free q a) ∧
      RoomIn q ρ pw (frozenSlice C.retention.free q) J.field.core.realDomain := by
  intro ρ q z pw
  have pos := (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually regular.vanishes.1
  have lim := regular.vanishes.2.comp (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop
  obtain ⟨K,hK,err⟩ := member.full_reference_error_of_start startError exogenous (pos.mono fun _ h => h.le)
  have move : PowerMove q z ρ pw := PowerMove.of_power large lim pos err
  obtain ⟨_,_,_,_,_,_,control,_⟩ := member
  have fixed : ∀ᶠ a in atTop, q a ∈ frozenSlice C.retention.free z a := Segment.reference_in_hit_slice control.1
  have opposite : ∀ᶠ a in atTop, z a ∈ frozenSlice C.retention.free q a :=
    fixed.mono fun a h j => (h j).symm
  exact ⟨move,opposite,move.symm.room fixed control.2.1.initial_ball⟩

/-- The power room of a member of an aligned block. -/
theorem MeasuredMember.reference_power_room (member : MeasuredMember i B plan refs p s w M order accuracy D C L st)
    (aligned : I.AnchorsKept V B.earlier) (start : p.Starts s) (exogenous : L.ExogenousAnchorsKept)
    (regular : w.Regular J) (large : (D.powers 0).availableSource < accuracy) :
    let ρ := C.hitScale (w.current J ∘ J.anchors.point)
    let q := J.anchors.point ∘ J.indexAt E C.earlier
    let z := C.atStart ∘ E.anchors.point
    let pw := (D.powers 0).availableSource
    PowerMove q z ρ pw ∧ (∀ᶠ a in atTop, z a ∈ frozenSlice C.retention.free q a) ∧
      RoomIn q ρ pw (frozenSlice C.retention.free q) J.field.core.realDomain :=
  member.reference_power_room_of_start (member.record_error_at_initial aligned start) exogenous regular large

#print axioms Segment.reference_in_hit_slice
#print axioms MeasuredMember.reference_power_room_of_start
#print axioms MeasuredMember.reference_power_room

end Hilbert16.CleanRoom
