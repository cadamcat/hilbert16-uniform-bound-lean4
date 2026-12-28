import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PromotionReferenceAlignment
import Hilbert16.CleanRoom.Tools.PromotionSelectedMemberLayout
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The measured member's selected reference records

The selected completed member has the same width, record tuple
and exogenous inputs on its exact new reference clock. The
original power-small record error survives that selection.
Source: `05-elimination.tex:383–401,636–673,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J E X' J' E' : Endpoint source}
  {C : Segment X J E} {D : Segment X' J' E'} (L : Layout C e r) (M : Layout D e r)

set_option backward.isDefEq.respectTransparency false in
/-- The selected member reads the original power-small discrepancy
at its own selected reference anchors. Exogenous values remain
exactly fixed. -/
theorem selected_reference_data {u t : ℕ → ℕ} (ht : StrictMono t)
    (start : J.SelectedFields J' u) (final : E.SelectedFields E' t)
    (clock : u ∘ J'.indexAt E' D.earlier = J.indexAt E C.earlier ∘ t)
    (map : HEq D.atStart C.atStart) (records : HEq M.records L.records) (exogenous : HEq M.exogenous L.exogenous)
    {w : StageWidth J} {w' : StageWidth J'} (width : HEq w' w)
    (kept : L.ExogenousAnchorsKept) {accuracy : ℕ}
    (error : L.RecordError (C.hitScale (w.current J ∘ J.anchors.point))
      (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) accuracy) :
    (D.hitScale (w'.current J' ∘ J'.anchors.point) =
      C.hitScale (w.current J ∘ J.anchors.point) ∘ t) ∧
    M.ExogenousAnchorsKept ∧
    M.RecordError (D.hitScale (w'.current J' ∘ J'.anchors.point))
      (fun a j => J'.anchors.point (J'.indexAt E' D.earlier a) (M.records j)) accuracy := by
  obtain ⟨BJ,HJ,rfl,_,pointsJ,_⟩ := start
  obtain ⟨BE,HE,rfl,_,pointsE,_⟩ := final
  have map' := eq_of_heq map
  have records' := eq_of_heq records
  have exogenous' := eq_of_heq exogenous
  have ww : w' = w := eq_of_heq width
  subst w'
  have ref (a : ℕ) : BJ.point (HJ.endpoint.indexAt HE.endpoint D.earlier a) =
      J.anchors.point (J.indexAt E C.earlier (t a)) := by
    rw [pointsJ]
    change J.anchors.point ((u ∘ HJ.endpoint.indexAt HE.endpoint D.earlier) a) = _
    rw [clock]
    rfl
  have hitScale : D.hitScale (w.current HJ.endpoint ∘ HJ.endpoint.anchors.point) =
      C.hitScale (w.current J ∘ J.anchors.point) ∘ t := by
    funext a
    change w.current J (BJ.point (HJ.endpoint.indexAt HE.endpoint D.earlier a)) =
      w.current J (J.anchors.point (J.indexAt E C.earlier (t a)))
    rw [ref]
  refine ⟨hitScale,?_,?_⟩
  · filter_upwards [ht.tendsto_atTop.eventually kept] with a ha j
    change D.atStart (BE.point a) (M.exogenous j) = BJ.point (HJ.endpoint.indexAt HE.endpoint D.earlier a) (M.exogenous j)
    rw [map',pointsE,exogenous',ref]
    exact ha j
  · obtain ⟨K,hK,bound⟩ := error
    refine ⟨K,hK,?_⟩
    filter_upwards [ht.tendsto_atTop.eventually bound] with a ha
    rw [hitScale]
    have record : M.record (BE.point a) = L.record (E.anchors.point (t a)) := by
      funext j
      change D.atStart (BE.point a) (M.records j) = C.atStart (E.anchors.point (t a)) (L.records j)
      rw [map',records',pointsE]
      rfl
    change ‖M.record (BE.point a) - (fun j => BJ.point (HJ.endpoint.indexAt HE.endpoint D.earlier a) (M.records j))‖ ≤ _
    rw [record,records',ref]
    exact ha

#print axioms selected_reference_data

end Hilbert16.CleanRoom.Layout
