import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SingleChange
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedHistorySuffix
/-! # Exact replay on the selected projected center

The matched selected physical parents have immediate lower
sections at the same clock. A selected member's entire suffix
replays there, including its original input maps and the exact
hits of the selected original center. Source:
`05-elimination.tex:636–673,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J E X' J' : Endpoint source} (C : Segment X J E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- Replay the literal selected member on matched section fields.
The new retest starts on the common identity clock. Every stage
and every input map is the selected original one. -/
theorem replay_selected_matched (hits : C.Hits)
    (a : ℕ → ℕ) (ha : StrictMono a)
    (physical : X.SelectedFields X' (C.clock ∘ J.indexAt E C.earlier ∘ a))
    (start : J.SelectedFields J' (J.indexAt E C.earlier ∘ a))
    (q : Retention X' J') (starts : q.Starts id)
    (node : HEq q.node C.retention.node) (free : HEq q.free C.retention.free)
    (ordinary : HEq q.ordinary C.retention.ordinary) (slot : HEq q.slot C.retention.slot) :
    ∃ (E' : Endpoint source) (D : Segment X' J' E') (t : ℕ → ℕ),
      StrictMono t ∧ D.Hits ∧ D.retention = q ∧ D.clock = id ∧ D.index = t ∧
      E.SelectedFields E' (a ∘ t) ∧ HEq D.changes C.changes ∧ HEq D.atStart C.atStart ∧
      HEq D.input C.input ∧ HEq D.retention.position C.retention.position ∧ HEq D.oldFree C.oldFree ∧
      ∀ j ≤ (E.instructions.drop J.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (J.path.length+j)).SelectedFields (E'.atStep (J'.path.length+j)) s ∧
        ∃ (old : (E.atStep (J.path.length+j)).Earlier E) (new : (E'.atStep (J'.path.length+j)).Earlier E'),
          HEq ((E'.atStep (J'.path.length+j)).inputAt E' new) ((E.atStep (J.path.length+j)).inputAt E old) ∧
          ∃ (p : J.Earlier (E.atStep (J.path.length+j))) (q : J'.Earlier (E'.atStep (J'.path.length+j))),
            HEq (J'.inputAt _ q) (J.inputAt _ p) := by
  obtain ⟨E',before,t,ht,final,list,maps,tick,stages⟩ := C.earlier.replay_selected_with_all_maps a ha start
  obtain ⟨BX,HX,rfl,_,pointsX,_⟩ := physical
  obtain ⟨BJ,HJ,rfl,_,pointsJ,_⟩ := start
  obtain ⟨BE,HE,rfl,freeE,pointsE,clockE⟩ := final
  have node' : q.node = C.retention.node := eq_of_heq node
  have free' : q.free = C.retention.free := eq_of_heq free
  have ordinary' : q.ordinary = C.retention.ordinary := eq_of_heq ordinary
  have slot' : q.slot = C.retention.slot := eq_of_heq slot
  let D : Segment HX.endpoint HJ.endpoint HE.endpoint :=
    { retention := q
      clock := id
      initial := starts
      earlier := before
      sameFlag := C.sameFlag
      sameFree := C.sameFree
      changes := C.changes
      expands := by
        rw [list,← C.expands]
        change HJ.endpoint.instructions ++ C.changes.flatMap Change.instructions =
          HJ.endpoint.instructions ++ (J.instructions ++ C.changes.flatMap Change.instructions).drop J.path.length
        rw [show J.path.length = J.instructions.length from (List.length_map _).symm,List.drop_left] }
  have inputMap : D.atStart = C.atStart := eq_of_heq maps
  have project : D.retention.project (𝕜 := ℝ) = C.retention.project := by
    change q.project = C.retention.project
    unfold Retention.project
    rw [ordinary',free']
    rfl
  have input : D.input = C.input := by
    funext x
    unfold Segment.input
    rw [project,inputMap]
  have pos : D.retention.position = C.retention.position := by
    change q.position = C.retention.position
    unfold Retention.position
    rw [ordinary',free']
    rfl
  have gFree : D.oldFree = C.oldFree := by
    funext j
    unfold Segment.oldFree
    change Fin.cast C.sameFree (q.free j) = _
    rw [free']
    rfl
  have gNode : D.oldNode = C.oldNode := by
    funext j
    unfold Segment.oldNode
    change Fin.cast C.sameFlag (q.node j) = _
    rw [node']
    rfl
  have time : D.index = t := tick
  have newHits : D.Hits := by
    refine ⟨hits.slots,?_,?_,?_,?_,?_,by rw [time]; exact ht,?_⟩
    · rw [input]
      exact hits.analytic
    · rw [input]
      exact hits.inside
    · intro x hx i
      rw [gNode,input]
      exact hits.current x hx i
    · intro x hx j
      rw [gFree,input]
      exact hits.explicit x hx j
    · intro i x hx
      rw [input]
      have name : D.outputSlot i hits.slots = C.outputSlot i hits.slots := by
        unfold Segment.outputSlot
        change Fin.castLE _ (q.slot i) = _
        rw [slot']
        rfl
      rw [name]
      exact hits.values i x hx
    · intro i
      rw [input,time]
      change C.input (BE.point i) = BX.point (t i)
      rw [pointsE,pointsX]
      exact hits.exact_hit (a (t i))
  exact ⟨HE.endpoint,D,t,ht,newHits,rfl,rfl,time,⟨BE,HE,rfl,freeE,pointsE,clockE⟩,
    HEq.rfl,heq_of_eq inputMap,heq_of_eq input,heq_of_eq pos,heq_of_eq gFree,stages⟩

#print axioms replay_selected_matched

end Hilbert16.CleanRoom.Segment
