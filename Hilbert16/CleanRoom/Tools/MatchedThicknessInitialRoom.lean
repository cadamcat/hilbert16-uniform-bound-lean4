import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.MatchedThicknessFloorCore
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The initial room at the completed clock

A primitive reference receipt for an ordinary continuation supplies
one for the empty active block by reading its same chronological hits
at their indices in the original block.
Source: `05-elimination.tex:636–649,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X W : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The extension is permitted on the unmodified block, with the
same primitive chart and reference points. -/
theorem permitted_identity (R : FloorPlan X) (B : Segment X X W)
    (allowed : R.Permitted B []) : R.Permitted (Segment.identity X) [] := by
  have first := B.earlier.same_first
  let u := X.indexAt W B.earlier
  obtain ⟨U,N,d,c,Z,D,H,g,s,size,prim,nodes,free,rows,a,v,t,ha,hv,ht,_,points,corr,room⟩ := allowed
  let Y := H.endpoint
  have transferred (K : Endpoint source) (same : W.first = K) :
      ∃ (g' : Retention K Y) (size' : N - K.n = R.extension.ordinaryCount - X.n),
        g'.Primitive s ∧ HEq g'.node R.extension.oldNode ∧ HEq g'.free R.free ∧
        R.primitiveRows (Z 0).core (size' ▸ Nat.sub_le N K.n) ∧
        (∀ a₀ (j : Fin Y.n), j ∉ range g'.ordinary →
          ∀ l : Fin R.extension.ordinaryCount, j.val = l.val →
            Y.field.ordinaryInput (Y.anchors.point (t a₀)) j = R.extension.flag.ordinary (a a₀) l) ∧
        (∀ a₀ (j : Fin R.extension.freeCount), j ∉ range g'.free →
          Y.field.freeInput (Y.anchors.point (t a₀)) j =
            R.extension.flag.sequence.scale (a a₀) (R.extension.signature.freeNode j)) ∧
        correctedFrom K W Y g' v t := by
    subst K
    exact ⟨g,size,prim,nodes,free,rows,fun a₀ => (points a₀).2.2.2.1,
      fun a₀ => (points a₀).2.2.2.2,corr⟩
  obtain ⟨g',size',prim',node',free',rows',ord',large',corr'⟩ := transferred X.first first
  refine ⟨U,N,d,c,Z,D,H,g',s,size',prim',node',free',rows',a,u ∘ v,t,ha,
    (Endpoint.indexAt_strictMono B.earlier).comp hv,ht,by simp,?_,?_,room⟩
  · intro j
    have p := points j
    have indices : W.index = X.index ∘ u := B.earlier.index_eq
    refine ⟨p.1.trans (congrFun indices (v j)),?_,p.2.2.1.trans (congrFun indices (v j)),ord' j,large' j⟩
    rw [Endpoint.indexAt_self,id_eq]
    exact p.2.1
  · apply correctedFrom.transport corr' (fun C before _ => before.trans B.earlier)
    intro C hX hW
    rw [show C.indexAt W hW = C.indexAt X hX ∘ u from Endpoint.indexAt_trans hX B.earlier]
    rfl

/-- The plain block uses the original numerical floor. -/
theorem realizes_identity (R : FloorPlan X) (B : Segment X X W) (plain : B.Plain)
    (δ : NumericalWidth) (h : R.Realizes B δ) : R.Realizes (Segment.identity X) δ := by
  obtain ⟨lim,c,K,hc,hK,cmp⟩ := h
  refine ⟨lim,c,K,hc,hK,?_⟩
  simpa only [plain.2,Segment.identity,id_eq] using cmp

#print axioms permitted_identity
#print axioms realizes_identity

end Hilbert16.CleanRoom.FloorPlan
