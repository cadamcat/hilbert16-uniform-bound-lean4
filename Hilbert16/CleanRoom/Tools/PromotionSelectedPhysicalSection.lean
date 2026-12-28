import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionPhysicalPoints
import Hilbert16.CleanRoom.Tools.SelectedCenterAnchors
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedReferenceSection
/-! # The immediate zero section of the selected physical reference

Selecting the completed reference records before changing the
transverse coordinate retains the original calculated lower fields
and their actual selected anchors. Source:
`05-elimination.tex:233–245,383–401,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionOf
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E J I : Endpoint source} (h : SectionOf E J) (pick : J.Earlier I)

set_option backward.isDefEq.respectTransparency false in
/-- The selected physical reference on the older parent has a
literal immediate zero section with the selected lower anchors. -/
theorem selected_physical_section (tail : List Instruction)
    (steps : I.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select)
    (B : PacketRegimeWitness E.field.core) (H : StageHistory source E.slots B)
    (S : Segment E E H.endpoint) (t : ℕ → ℕ) (ht : StrictMono t) (w : ℕ → ℝ)
    (index : E.indexAt H.endpoint S.earlier = E.indexAt I (h.2.2.2.1.trans pick) ∘ t)
    (points : ∀ a, B.point a = Function.update (E.anchors.point (E.indexAt I (h.2.2.2.1.trans pick) (t a))) h.transverseIndex (w (t a))) :
    ∃ K : Endpoint source, ∃ sec : SectionOf H.endpoint K,
      I.SelectedFields K t ∧ (∀ a, H.endpoint.anchors.point a sec.transverseIndex = w (t a)) := by
  let u := J.indexAt I pick ∘ t
  have hu : StrictMono u := (Endpoint.indexAt_strictMono pick).comp ht
  have free : H.oldFree = E.oldFree := by
    obtain ⟨eq,read⟩ := S.earlier.oldFree
    ext j
    have hr := read j
    change Fin.cast eq (E.oldFree j) = H.oldFree j at hr
    simpa using congrArg Fin.val hr.symm
  have time : H.endpoint.index = J.index ∘ u := by
    rw [S.earlier.index_eq,index]
    funext a
    exact (congrFun (h.2.2.2.1.trans pick).index_eq (t a)).symm.trans (congrFun pick.index_eq (t a))
  have retained (a : ℕ) (j : Fin (E.n+E.k)) (ne : j.val ≠ J.n) :
      B.point a j = E.inputAt J h.2.2.2.1 (J.anchors.point (u a)) j := by
    have diff : j ≠ h.transverseIndex := by
      intro eq
      apply ne
      simpa only [SectionOf.transverseIndex,Fin.val_castAdd,Fin.val_cast,Fin.val_last] using congrArg Fin.val eq
    rw [points,h.physical_reference_update pick tail steps only w,Function.update_of_ne diff,
      Endpoint.inputAt_trans h.2.2.2.1 pick,Function.comp_apply,pick.select_only_anchors tail steps only]
    rfl
  obtain ⟨K,sec,selected⟩ := h.2.2.2.1.selected_section_at_reference h.2.2.2.2 h.2.2.2.1 B H u hu free time retained
  have lower := (pick.select_only_receipt tail steps only).cancel selected
  have dim : K.n = J.n := by
    have e := sec.1
    have f := h.1
    change E.n = K.n+1 at e
    omega
  have pos : sec.transverseIndex = h.transverseIndex := Fin.ext dim
  refine ⟨K,sec,lower,fun a => ?_⟩
  change B.point a sec.transverseIndex = _
  rw [pos,points,Function.update_self]

#print axioms selected_physical_section

end Hilbert16.CleanRoom.SectionOf
