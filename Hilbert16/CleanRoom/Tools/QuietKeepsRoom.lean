import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.PaddedEndpoint
import Hilbert16.CleanRoom.Tools.PaddedQuietCopy
import Hilbert16.CleanRoom.Tools.QuietCopy
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The room about the final anchors of a calculation read again

A calculation read again along a selection of its end, with the same retention,
keeps the room about its final anchors: the end has the fields of the old end,
its anchors are the old anchors along the selection, and its old free inputs are
the old ones.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:59–98,233–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

variable {X J E X' J' E' : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The room about the final anchors of a calculation read again. -/
theorem QuietCopy.keepsRoom {C : Segment X J E} {D : Segment X' J' E'} {s t : ℕ → ℕ}
    (q : C.QuietCopy D s t) {ρ ρ' : ℕ → ℝ} (width : ∀ a, D.hitScale ρ' a = C.hitScale ρ (t a))
    (h : C.KeepsRoom ρ) : D.KeepsRoom ρ' := by
  obtain ⟨physical, final, ht, hn, hk, hm, hd, _, _, _, _, _, _, _, free, _⟩ := q
  obtain ⟨BX, HX, rfl, _, _, _⟩ := physical
  obtain ⟨BE, HE, rfl, oldE, pointsE, _⟩ := final
  obtain ⟨Tag', m', k', n', d', F', b', slots', anchors', history'⟩ := J'
  change n' = J.n at hn
  change k' = J.k at hk
  change m' = J.m at hm
  change d' = J.d at hd
  subst hn hk hm hd
  have sameFree := eq_of_heq free
  obtain ⟨c, power, hc, ev⟩ := h
  refine ⟨c, power, hc, ?_⟩
  filter_upwards [ht.tendsto_atTop.eventually ev] with a ha x near fixed seg
  have anchor : HE.endpoint.anchors.point a = E.anchors.point (t a) := congrFun pointsE a
  have oldFree : HE.endpoint.oldFree = E.oldFree := oldE
  have dFree : D.oldFree = C.oldFree := by
    funext j
    apply Fin.ext
    change (D.retention.free j).val = (C.retention.free j).val
    rw [sameFree]
    rfl
  change x ∈ E.field.core.freeDomain
  apply ha x
  · change dist x (E.field.freeInput (HE.endpoint.anchors.point a)) < c * D.hitScale ρ' a ^ power at near
    rw [anchor, width a] at near
    exact near
  · intro j
    have f := fixed j
    change x (HE.endpoint.oldFree j) = E.field.freeInput (HE.endpoint.anchors.point a) (HE.endpoint.oldFree j) at f
    rw [oldFree, anchor] at f
    exact f
  · change segment ℝ (fun j => E.field.freeInput (HE.endpoint.anchors.point a) (D.oldFree j))
      (fun j => x (D.oldFree j)) ⊆ X.field.core.freeDomain at seg
    rw [anchor, dFree] at seg
    exact seg

/-- The scalings read as their widths keep the room about the final anchors. -/
theorem asThickness_keepsRoom {X I E : Endpoint source} (C : Segment X I E) {ρ : ℕ → ℝ}
    (h : C.KeepsRoom ρ) : C.asThickness.KeepsRoom ρ := h

set_option backward.isDefEq.respectTransparency false in
/-- The padded calculation keeps the room about the final anchors. -/
theorem padded_keepsRoom {X I E : Endpoint source} (C : Segment X I E) {ρ : ℕ → ℝ}
    (h : C.KeepsRoom ρ) : C.padded.KeepsRoom ρ :=
  C.padded_quietCopy.keepsRoom (fun a => congrArg ρ (congrFun (C.earlier.padAfter_indexAt le_rfl) a)) h

end Segment

#print axioms Segment.QuietCopy.keepsRoom
#print axioms Segment.padded_keepsRoom

end Hilbert16.CleanRoom
