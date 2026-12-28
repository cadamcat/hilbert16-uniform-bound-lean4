import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Tools.PromotionSectionIndex
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Exact retained numerical coordinates across the zero section

Projection deletes the final ordinary coordinate and no other
independent coordinate. In particular all free scale values are
unchanged at the selected physical and lower references. Source:
`05-elimination.tex:120–135,233–245,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionOf
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I J : Endpoint source} (h : SectionOf I J)

/-- Each lower ordinary anchor value is the corresponding ordinary
value at the physical parent. -/
theorem anchor_ordinary (a : ℕ) (j : Fin J.n) :
    J.anchors.point a (Fin.castAdd J.k j) =
      I.anchors.point a (Fin.castAdd I.k (Fin.cast h.1.symm j.castSucc)) := by
  have eq := Endpoint.restrict_anchors h.2.2.2.1 h.2.2.2.2 a
    (Fin.castAdd I.k (Fin.cast h.1.symm j.castSucc)) (Fin.castAdd J.k j) (.inl ⟨j.isLt,rfl⟩)
  rw [h.index_id] at eq
  exact eq.symm

/-- Each lower free scale equals the physical reference free scale
on the unchanged independent free block. -/
theorem anchor_free_scale (a : ℕ) (j : Fin J.k) :
    J.anchors.flag.scale a (J.F.freeNode j) =
      I.anchors.flag.scale a (I.F.freeNode (Fin.cast h.2.1.symm j)) := by
  have pos : J.n < (Fin.natAdd I.n (Fin.cast h.2.1.symm j)).val ∧
      (Fin.natAdd J.n j).val+1 = (Fin.natAdd I.n (Fin.cast h.2.1.symm j)).val := by
    have dim := h.1
    simp only [Fin.val_natAdd,Fin.val_cast]
    omega
  have eq := Endpoint.restrict_anchors h.2.2.2.1 h.2.2.2.2 a _ _ (.inr pos)
  rw [h.index_id] at eq
  have eq' : J.anchors.point a (Fin.natAdd J.n j) = I.anchors.point a (Fin.natAdd I.n (Fin.cast h.2.1.symm j)) := eq.symm
  rw [J.anchors.flag_scale,I.anchors.flag_scale,packet_real_free_scale,packet_real_free_scale]
  exact eq'

#print axioms anchor_ordinary
#print axioms anchor_free_scale

end Hilbert16.CleanRoom.SectionOf
