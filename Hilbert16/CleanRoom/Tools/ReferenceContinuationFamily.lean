import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RegularFloors
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ComparableReferenceRoom
import Hilbert16.CleanRoom.Tools.ReferenceChartFamily
import Hilbert16.CleanRoom.Tools.RegularContinuationReceipt
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The compatible regular family at a numerical reference width

The chart and its ordinary continuation have fixed numerical
power rooms on the common reference sequence. Every subsequent
regular multiplier uses those same charts and can double the room
exponents before the member powers and accuracy are chosen.
Source: `05-elimination.tex:636–685,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open InductionCases

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W K : Endpoint source} {R : FloorPlan X} {r : ℕ → ℕ}
  {Y : Fin (X.d+1) → RealPacketField U R.extension.signature R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
  {D : PacketRegimeWitness (Y 0).core} {H : StageHistory source Y D} {p : Retention X H.endpoint}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected initial chart and its actual completion supply
both power rooms for each allowed width unit. -/
theorem reference_continuation_family (B : Segment X X W) (hr : StrictMono r)
    (v : ℕ → ℕ) (hv : StrictMono v) (clock : R.extension.subsequence ∘ r = B.index ∘ v)
    (chron : p.chronological (R.extension.subsequence ∘ r))
    (start : p.LiteralStart (R.extension.subsequence ∘ r))
    (node : p.node = R.extension.oldNode) (free : p.free = R.free) (ord : p.ordinary = R.extension.retainedOrdinary)
    (added : R.addedRows (Y 0).core) (primitiveRows : R.PrimitiveRowsAtStart H.endpoint)
    (small : ∀ᶠ a in atTop, ∀ j, j ∉ range p.ordinary →
      D.point a (Fin.castAdd R.extension.freeCount j) = R.extension.flag.ordinary (r a) j)
    (large : ∀ᶠ a in atTop, ∀ j, j ∉ range p.free →
      D.point a (Fin.natAdd R.extension.ordinaryCount j) = R.extension.flag.sequence.scale (r a) (R.extension.signature.freeNode j))
    (g : Retention W K) (s : ℕ → ℕ) (earlier : H.endpoint.Earlier K)
    (aligned : H.endpoint.path.length + W.path.length = K.path.length + X.path.length)
    (comp : g.chronological s) (insertion : g.sameInsertion p)
    (primitive : ∃ (q : Retention W.first K.first) (u : ℕ → ℕ), q.Primitive u ∧ g.sameInsertion q)
    (kept : H.endpoint.AnchorsKept K earlier) (pw : ℕ) (hpw : 1 ≤ pw)
    (roomI : RoomIn H.endpoint.anchors.point (R.value ∘ r) pw
      (frozenSlice p.free H.endpoint.anchors.point) H.endpoint.field.core.realDomain)
    (roomK : RoomIn K.anchors.point (R.value ∘ r ∘ H.endpoint.indexAt K earlier) pw
      (frozenSlice g.free K.anchors.point) K.field.core.realDomain) :
    R.OnChart fun J p t w => ∃ (v : ℕ → ℕ), StrictMono v ∧ t = B.index ∘ v ∧
      ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
        (frozenSlice p.free J.anchors.point) J.field.core.realDomain ∧
        RegularContinuationReceipt B p (w.current J ∘ J.anchors.point) := by
  obtain ⟨point,scales,reg,width⟩ := reference_chart_values hr chron node free ord added small large
  refine ⟨U,X.d,Y,D,H,p,r,hr,node,free,ord,point,scales,primitiveRows,start,reg,width,?_⟩
  intro w same new moderate
  have cmp : ∀ᶠ a in atTop, (w.current H.endpoint ∘ H.endpoint.anchors.point) a ^ 2 ≤ (R.value ∘ r) a := by
    filter_upwards [new.square_le reg same,width] with a bound eq
    exact bound.trans_eq eq
  have cmpK := (Endpoint.indexAt_strictMono earlier).tendsto_atTop.eventually cmp
  have roomI' := roomI.of_square_le cmp
  have roomK' := roomK.of_square_le cmpK
  refine ⟨v,hv,clock,2*pw,by omega,roomI',?_⟩
  apply K.reached
  exact ⟨g,s,earlier,aligned,comp,insertion,primitive,kept,2*pw,by omega,roomK'⟩

#print axioms reference_continuation_family

end Hilbert16.CleanRoom.FloorPlan
