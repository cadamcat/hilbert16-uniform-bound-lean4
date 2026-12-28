import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedHistorySuffix
import Hilbert16.CleanRoom.Tools.LiteralSlots
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The completed active segment on a matched reference start -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I I' E : Endpoint source}

namespace Segment

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Once a matched initial chart is realized at the actual completed
reference points, the same active list has an actual replay on that
chart. All the original hits, input maps and the order of the added
reference positions are carried through the new clock. -/
theorem completed_reference_on_start_with_maps (B : Segment X I E) (hits : B.Hits)
    (calculus : Packages.FormulaPacketClosure source)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (regimes : ∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
      ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ E.anchors.point ∘ t))
    (ref : I.FieldsAt I' (B.atStart ∘ E.anchors.point ∘ t) (I.indexAt E B.earlier ∘ t))
    (p : Retention X I') (start : p.LiteralStart (B.index ∘ t))
    (node : HEq p.node B.retention.node) (free : HEq p.free B.retention.free)
    (ordinary : HEq p.ordinary B.retention.ordinary)
    (refs : Fin r ↪ Fin (I.n+I.k)) (added : References B refs) :
    ∃ (E' : Endpoint source) (C : Segment X I' E') (v : ℕ → ℕ) (refs' : Fin r ↪ Fin (I'.n+I'.k)),
      StrictMono v ∧ C.Hits ∧ C.retention = p ∧ C.clock = B.index ∘ t ∧
      C.index = B.index ∘ t ∘ v ∧ HEq C.changes B.changes ∧ HEq C.input B.input ∧
      HEq C.atStart B.atStart ∧ HEq C.retention.position B.retention.position ∧
      HEq C.oldFree B.oldFree ∧ HEq refs' refs ∧ References C refs' ∧
      E.SelectedFields E' (t ∘ v) ∧ I'.AnchorsKept E' C.earlier ∧
      ∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (I.path.length+j)).FieldsAt (E'.atStep (I'.path.length+j))
          ((E.atStep (I.path.length+j)).inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s)
          ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) ∘ s) ∧
          ∃ (old : I.Earlier (E.atStep (I.path.length+j))) (new : I'.Earlier (E'.atStep (I'.path.length+j))),
            HEq (I'.inputAt _ new) (I.inputAt _ old) := by
  obtain ⟨E',g,v,hv,sel,list,maps,tick,stages⟩ := B.earlier.replay_completed_with_maps calculus t ht regimes ref
  obtain ⟨BI,HI,rfl,_,readI,clockI⟩ := ref
  obtain ⟨BE,HE,rfl,_,readE,clockE⟩ := sel
  let C : Segment X HI.endpoint HE.endpoint :=
    { retention := p
      clock := B.index ∘ t
      initial := start.starts
      earlier := g
      sameFlag := g.current.choose.symm
      sameFree := g.oldFree.choose
      changes := B.changes
      expands := by
        rw [list,← B.expands,show I.path.length = I.instructions.length from (List.length_map _).symm,List.drop_left] }
  have exactClock : C.index = B.index ∘ t ∘ v := by
    change (B.index ∘ t) ∘ HI.endpoint.indexAt HE.endpoint g = _
    rw [tick]
    rfl
  have atStartEq : C.atStart = B.atStart := eq_of_heq maps
  have sameNode := eq_of_heq node
  have sameFree := eq_of_heq free
  have sameOrd := eq_of_heq ordinary
  have inputEq : C.input = B.input := by
    funext x
    change p.project (C.atStart x) = B.retention.project (B.atStart x)
    rw [atStartEq]
    simp only [Retention.project,sameOrd,sameFree]
    rfl
  have oldNodeEq : C.oldNode = B.oldNode := by
    funext i
    change Fin.cast C.sameFlag (p.node i) = Fin.cast B.sameFlag (B.retention.node i)
    rw [sameNode]
    rfl
  have oldFreeEq : C.oldFree = B.oldFree := by
    funext j
    change Fin.cast C.sameFree (p.free j) = Fin.cast B.sameFree (B.retention.free j)
    rw [sameFree]
    rfl
  have slots : X.d ≤ HE.endpoint.d := hits.slots
  have Ch : C.Hits := by
    refine ⟨slots,?_,?_,?_,?_,?_,C.index_strict,?_⟩
    · rw [inputEq]
      exact hits.analytic
    · rw [inputEq]
      exact hits.inside
    · intro x hx i
      rw [oldNodeEq,inputEq]
      exact hits.current x hx i
    · intro x hx i
      rw [oldFreeEq,inputEq]
      exact hits.explicit x hx i
    · intro i x hx
      rw [inputEq]
      have name : C.outputSlot i slots = B.outputSlot i hits.slots := Fin.ext
        ((C.outputSlot_val start.count i _).trans (B.outputSlot_val start.count i _).symm)
      rw [name]
      exact hits.values i x hx
    · intro a
      rw [inputEq,exactClock]
      change B.input (BE.point a) = X.anchors.point (B.index (t (v a)))
      rw [readE]
      exact hits.exact_hit (t (v a))
  have kept : HI.endpoint.AnchorsKept HE.endpoint g := Eventually.of_forall fun a => by
    rw [tick]
    change C.atStart (BE.point a) = BI.point (v a)
    rw [atStartEq,readE,readI]
    rfl
  have posEq : C.retention.position = B.retention.position := by
    funext i
    simp only [C,Retention.position,sameOrd,sameFree]
    rfl
  have references : References C refs := by
    unfold References at added ⊢
    rw [posEq]
    exact added
  exact ⟨HE.endpoint,C,v,refs,hv,Ch,rfl,rfl,exactClock,HEq.rfl,heq_of_eq inputEq,
    maps,heq_of_eq posEq,heq_of_eq oldFreeEq,HEq.rfl,references,⟨BE,HE,rfl,by assumption,readE,clockE⟩,kept,stages⟩

/-- The selected completed segment and its fields, retaining the
previous interface without the individual prefix maps. -/
theorem completed_reference_on_start (B : Segment X I E) (hits : B.Hits)
    (calculus : Packages.FormulaPacketClosure source)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (regimes : ∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
      ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ E.anchors.point ∘ t))
    (ref : I.FieldsAt I' (B.atStart ∘ E.anchors.point ∘ t) (I.indexAt E B.earlier ∘ t))
    (p : Retention X I') (start : p.LiteralStart (B.index ∘ t))
    (node : HEq p.node B.retention.node) (free : HEq p.free B.retention.free)
    (ordinary : HEq p.ordinary B.retention.ordinary)
    (refs : Fin r ↪ Fin (I.n+I.k)) (added : References B refs) :
    ∃ (E' : Endpoint source) (C : Segment X I' E') (v : ℕ → ℕ) (refs' : Fin r ↪ Fin (I'.n+I'.k)),
      StrictMono v ∧ C.Hits ∧ C.retention = p ∧ C.clock = B.index ∘ t ∧
      C.index = B.index ∘ t ∘ v ∧ HEq C.changes B.changes ∧ HEq C.input B.input ∧
      HEq C.atStart B.atStart ∧ HEq refs' refs ∧ References C refs' ∧
      E.SelectedFields E' (t ∘ v) ∧ I'.AnchorsKept E' C.earlier ∧
      ∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (I.path.length+j)).FieldsAt (E'.atStep (I'.path.length+j))
          ((E.atStep (I.path.length+j)).inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s)
          ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) ∘ s) := by
  obtain ⟨E',C,v,refs',hv,Ch,ret,clock,idx,changes,input,map,_,_,refsEq,added',sel,kept,stages⟩ :=
    B.completed_reference_on_start_with_maps hits calculus t ht regimes ref p start node free ordinary refs added
  refine ⟨E',C,v,refs',hv,Ch,ret,clock,idx,changes,input,map,refsEq,added',sel,kept,fun j hj => ?_⟩
  obtain ⟨s,hs,receipt,_⟩ := stages j hj
  exact ⟨s,hs,receipt⟩

#print axioms completed_reference_on_start_with_maps
#print axioms completed_reference_on_start

end Segment
end Hilbert16.CleanRoom
