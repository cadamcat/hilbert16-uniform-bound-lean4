import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.CorrectedThicknessExogenous
/-! # Exact exogenous references through a completed prefix

The pending exogenous slots are unchanged in the earlier completed
block. Their values are fixed by the subsequent thickness correction
at the prescribed references, and the actual chronological input
maps transport those exact values back to the original start.
Source: `05-elimination.tex:84–98,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e e' r r' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y J K E : Endpoint source} {C : Segment X J K} {S : Segment Y K E}
  {M : Layout S e' r'} {U : Segment K K E} {L : Layout (C.extend U) e r}

set_option backward.isDefEq.respectTransparency false in
/-- The participating exogenous inputs can be traced through the
fixed completed prefix, with no change in their reference values. -/
theorem exogenous_kept_extend (same : U.atStart = S.atStart)
    (positions : Fin e → Fin e')
    (before : J.AnchorsKept K C.earlier) (after : M.ExogenousAnchorsKept)
    (trace : ∀ x ∈ K.field.core.realDomain, ∀ j,
      C.atStart x (L.exogenous j) = x (M.exogenous (positions j))) : L.ExogenousAnchorsKept := by
  filter_upwards [(Endpoint.indexAt_strictMono S.earlier).tendsto_atTop.eventually before,after] with a hb ha j
  change (C.extend U).atStart (E.anchors.point a) (L.exogenous j) = _
  rw [Segment.extend_atStart,Function.comp_apply,same]
  calc C.atStart (S.atStart (E.anchors.point a)) (L.exogenous j) =
        S.atStart (E.anchors.point a) (M.exogenous (positions j)) := trace _ (S.earlier.inside _ (E.anchors.admissible a)) j
    _ = K.anchors.point (K.indexAt E S.earlier a) (M.exogenous (positions j)) := ha (positions j)
    _ = C.atStart (K.anchors.point (K.indexAt E S.earlier a)) (L.exogenous j) := (trace _ (K.anchors.admissible _) j).symm
    _ = _ := ?_
  change C.atStart (K.anchors.point (K.indexAt E S.earlier a)) (L.exogenous j) =
    J.anchors.point (J.indexAt E (C.earlier.trans U.earlier) a) (L.exogenous j)
  rw [Endpoint.indexAt_trans C.earlier U.earlier,Function.comp_apply]
  exact congrFun hb (L.exogenous j)

#print axioms exogenous_kept_extend

end Hilbert16.CleanRoom.Layout
