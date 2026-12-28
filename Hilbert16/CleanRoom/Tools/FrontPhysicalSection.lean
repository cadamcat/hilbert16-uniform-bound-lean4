import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.FrontSelectedReplay
import Hilbert16.CleanRoom.Tools.PromotionSelectedPhysicalSection
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedHistorySuffix
import Hilbert16.CleanRoom.Tools.SelectedReferenceSection
import Hilbert16.CleanRoom.Tools.UnboundedAnchorRead
/-! # The selected physical section along selections and cuts

A suffix of selections and product cuts keeps every coordinate of the anchors:
it carries each anchor to its exact earlier indexed anchor. The physical
reference on the older parent therefore has a literal immediate zero section
with the selected lower anchors also when the lower chart continues the
section by selections and cuts; the lower chart is then the replay of that
suffix on the section.
Source: `05-elimination.tex:383–401,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {J Z : Endpoint source}

/-- Every input place follows itself through selections and cuts. -/
theorem front_only_follows (tail : List Instruction) (all : ∀ i ∈ tail, i.Front) (j : InputPlace) :
    Follows Instruction.keeps tail j j := by
  induction tail with
  | nil => rfl
  | cons i tail ih =>
    have hi := all i List.mem_cons_self
    refine ⟨j, ?_, ih (fun i' hi' => all i' (List.mem_cons_of_mem _ hi'))⟩
    cases i <;> first | rfl | exact hi.elim

/-- A suffix of selections and cuts carries the entire anchor to its exact
earlier indexed anchor. -/
theorem Earlier.front_only_anchors (h : J.Earlier Z)
    (tail : List Instruction) (steps : Z.instructions = J.instructions ++ tail)
    (all : ∀ i ∈ tail, i.Front) :
    ∀ a, J.inputAt Z h (Z.anchors.point a) = J.anchors.point (J.indexAt Z h a) := by
  have maps := Z.retained_suffixes J h
  have anchors := Z.retained_anchor_suffixes J h
  have suffix : Z.instructions.drop J.instructions.length = tail := by
    rw [steps,List.drop_append_of_le_length le_rfl]
    simp
  rw [suffix] at maps anchors
  have none : ∀ i ∈ tail, i ≠ .adjust := by
    intro i hi bad
    have f := all i hi
    rw [bad] at f
    exact f
  obtain ⟨_,_,read⟩ := maps
  obtain ⟨_,actual⟩ := anchors none
  intro a
  funext j
  let place := InputPlace.ofIndex j
  have follow := front_only_follows tail all place
  have valid := InputPlace.valid_index j
  have left := (read place place follow valid).2 (Z.anchors.point a)
  have right := (actual place place follow valid).2 a
  exact ((InputPlace.read_index _ j).symm.trans left).trans
    (right.symm.trans (InputPlace.read_index _ j))

#print axioms front_only_follows
#print axioms Earlier.front_only_anchors

end Hilbert16.CleanRoom.Endpoint

namespace Hilbert16.CleanRoom.SectionOf

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E J I : Endpoint source} (h : SectionOf E J) (pick : J.Earlier I)

/-- The physical reference is the actual parent anchor with its transverse
coordinate replaced, also when the lower chart continues the section by
selections and cuts. Every other coordinate is read exactly from the selected
lower anchor. -/
theorem physical_reference_update_front (tail : List Instruction)
    (steps : I.instructions = J.instructions ++ tail) (front : ∀ i ∈ tail, i.Front)
    (w : ℕ → ℝ) (a : ℕ) :
    Function.update (E.anchors.point (E.indexAt I (h.2.2.2.1.trans pick) a)) h.transverseIndex (w a) =
      Function.update (E.inputAt I (h.2.2.2.1.trans pick) (I.anchors.point a)) h.transverseIndex (w a) := by
  funext i
  rcases h.cases_index i with rfl | ⟨j,rfl⟩
  · simp
  simp only [Function.update_of_ne (h.ne_transverse j)]
  rw [Endpoint.inputAt_trans h.2.2.2.1 pick,Endpoint.indexAt_trans h.2.2.2.1 pick]
  change E.anchors.point (E.indexAt J h.2.2.2.1 (J.indexAt I pick a)) (h.inclusion j) =
    E.inputAt J h.2.2.2.1 (J.inputAt I pick (I.anchors.point a)) (h.inclusion j)
  rw [pick.front_only_anchors tail steps front]
  obtain ⟨_,_,_,read,_⟩ := Endpoint.restrict_inputAt h.2.2.2.1 h.2.2.2.2
  have pos : ((h.inclusion j).val < J.n ∧ j.val = (h.inclusion j).val) ∨
      (J.n < (h.inclusion j).val ∧ j.val+1 = (h.inclusion j).val) := by
    rw [h.inclusion_val]
    split <;> omega
  rw [read _ _ _ pos]
  exact Endpoint.restrict_anchors h.2.2.2.1 h.2.2.2.2 _ _ _ pos

set_option backward.isDefEq.respectTransparency false in
/-- The selected physical reference on the older parent has a literal
immediate zero section with the selected lower anchors, also when the lower
chart continues the section by selections and cuts. The lower chart is then
the replay of that suffix on the zero section, on the same fields. -/
theorem selected_physical_section_front (tail : List Instruction)
    (steps : I.instructions = J.instructions ++ tail) (front : ∀ i ∈ tail, i.Front)
    (B : PacketRegimeWitness E.field.core) (H : StageHistory source E.slots B)
    (S : Segment E E H.endpoint) (t : ℕ → ℕ) (ht : StrictMono t) (w : ℕ → ℝ)
    (index : E.indexAt H.endpoint S.earlier = E.indexAt I (h.2.2.2.1.trans pick) ∘ t)
    (points : ∀ a, B.point a = Function.update (E.anchors.point (E.indexAt I (h.2.2.2.1.trans pick) (t a)))
      h.transverseIndex (w (t a))) :
    ∃ (K : Endpoint source) (sec : SectionOf H.endpoint K) (K' : Endpoint source) (g : K.Earlier K'),
      I.SelectedFields K' t ∧ K'.instructions = K.instructions ++ tail ∧
      HEq (K.inputAt K' g) (J.inputAt I pick) ∧ K.indexAt K' g = id ∧
      (∀ a, H.endpoint.anchors.point a sec.transverseIndex = w (t a)) := by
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
    rw [points,h.physical_reference_update_front pick tail steps front w,Function.update_of_ne diff,
      Endpoint.inputAt_trans h.2.2.2.1 pick,Function.comp_apply,pick.front_only_anchors tail steps front]
    rfl
  obtain ⟨K,sec,selected⟩ := h.2.2.2.1.selected_section_at_reference h.2.2.2.2 h.2.2.2.1 B H u hu free time retained
  have drop : I.instructions.drop J.path.length = tail := by
    rw [steps, show J.path.length = J.instructions.length by simp [Endpoint.instructions], List.drop_left]
  obtain ⟨K',g,sel,instrs,maps,tick⟩ := pick.replay_front (by rw [drop]; exact front) t ht selected
  have dim : K.n = J.n := by
    have e := sec.1
    have f := h.1
    change E.n = K.n+1 at e
    omega
  have pos : sec.transverseIndex = h.transverseIndex := Fin.ext dim
  refine ⟨K,sec,K',g,sel,by rw [instrs, drop],maps,tick,fun a => ?_⟩
  change B.point a sec.transverseIndex = _
  rw [pos,points,Function.update_self]

#print axioms physical_reference_update_front
#print axioms selected_physical_section_front

end Hilbert16.CleanRoom.SectionOf
