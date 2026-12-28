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
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CenterRecordAtInitial
import Hilbert16.CleanRoom.Tools.MeasuredCenterWidth
import Hilbert16.CleanRoom.Tools.MeasuredReferenceRoom
import Hilbert16.CleanRoom.Tools.SelectedWidthLogRoom
import Hilbert16.CleanRoom.WidthScale
/-! # Calibration at the measured lower reference

Choose the initial power from the lower prefix invariant before
accuracy. A measured member beyond this power has its corrected
hit in the same fixed-free power ball as its selected reference.
The width logarithm on this ball gives a bounded error, preserving
the fixed lower conditioning profile at the new thickness width.
Source: `05-elimination.tex:636–685,891–909,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e count : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I V J K E : Endpoint source} {i : Fin (Y.d+1)}
  {B : Segment Y I V} {refs : Fin count ↪ Fin (I.n+I.k)} {plan : List (PendingStep I.m I.k)}
  {p : Retention I J} {s : ℕ → ℕ} {u : StageWidth J}
  {C : Segment Y J E} {L : Layout C e count} {D : PrefixData J}
  {M order accuracy st : ℕ}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The measured member itself supplies the common convex room
needed for its corrected-reference logarithmic width estimate. -/
theorem reference_width_error_of_accurate_member_of_start (R : LiftRequest X K L)
    (calculus : Packages.FormulaPacketClosure source) (regular : u.Regular J)
    (width : EqOn (u.current J) (R.width.current K ∘ K.inputAt J R.augmented.2.2.2.1) J.field.core.realDomain)
    (member : MeasuredMember i B plan refs p s u M order accuracy D C L st)
    (startError : L.RecordError (C.hitScale (u.current J ∘ J.anchors.point))
      (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) accuracy)
    (exogenous : L.ExogenousAnchorsKept)
    (large : max 1 (D.powers 0).availableSource < accuracy) :
    ∀ᶠ a in atTop, |Real.log (R.referenceWidth a) - Real.log (C.hitScale (u.current J ∘ J.anchors.point) a)| ≤ 1 := by
  let pw := max 1 (D.powers 0).availableSource
  let ρ := C.hitScale (u.current J ∘ J.anchors.point)
  let q := J.anchors.point ∘ J.indexAt E C.earlier
  let z := C.atStart ∘ E.anchors.point
  have pos := (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually regular.vanishes.1
  have lim := regular.vanishes.2.comp (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop
  have units : ∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1 :=
    (pos.mono fun _ h => h.le).and (lim.eventually (ge_mem_nhds one_pos))
  obtain ⟨_,fixed,room⟩ := member.reference_power_room_of_start startError exogenous regular ((le_max_right _ _).trans_lt large)
  have bigRoom : RoomIn q ρ pw (frozenSlice C.retention.free q) J.field.core.realDomain :=
    room.raise_power units (le_max_right _ _)
  have freezes : ∀ j, J.oldFree j ∈ range C.retention.free := fun j => ⟨Y.oldFree j,C.retention.oldFree j⟩
  obtain ⟨c,hc,_,jets,smooth⟩ := regular.selected_log_room calculus (Endpoint.indexAt_strictMono C.earlier)
    (le_max_left _ _) freezes bigRoom
  obtain ⟨H,hH,error⟩ := member.full_reference_error_of_start startError exogenous (pos.mono fun _ h => h.le)
  have move : PowerMove q z ρ pw := PowerMove.of_power large lim pos error
  let S := region q ρ pw (frozenSlice C.retention.free q) c
  have convex : ∀ᶠ a in atTop, Convex ℝ (S a) ∧ q a ∈ S a ∧ R.hit a ∈ S a := by
    filter_upwards [pos,move c hc,fixed] with a hp hm hf
    refine ⟨(convex_ball _ _).inter (frozenSlice_convex _ _ _),
      ⟨mem_ball_self (mul_pos hc (pow_pos hp _)),frozenSlice_anchor _ _ _⟩,?_⟩
    exact ⟨hm,hf⟩
  exact R.reference_width_error_of_measured_of_start regular width member startError exogenous (by omega) S jets smooth convex

/-- The logarithmic width error at an accurate member of an aligned block. -/
theorem reference_width_error_of_accurate_member (R : LiftRequest X K L)
    (calculus : Packages.FormulaPacketClosure source) (regular : u.Regular J)
    (width : EqOn (u.current J) (R.width.current K ∘ K.inputAt J R.augmented.2.2.2.1) J.field.core.realDomain)
    (member : MeasuredMember i B plan refs p s u M order accuracy D C L)
    (aligned : I.AnchorsKept V B.earlier) (start : p.Starts s) (exogenous : L.ExogenousAnchorsKept)
    (large : max 1 (D.powers 0).availableSource < accuracy) :
    ∀ᶠ a in atTop, |Real.log (R.referenceWidth a) - Real.log (C.hitScale (u.current J ∘ J.anchors.point) a)| ≤ 1 :=
  R.reference_width_error_of_accurate_member_of_start calculus regular width member
    (member.record_error_at_initial aligned start) exogenous large

#print axioms reference_width_error_of_accurate_member_of_start
#print axioms reference_width_error_of_accurate_member

end Hilbert16.CleanRoom.LiftRequest
