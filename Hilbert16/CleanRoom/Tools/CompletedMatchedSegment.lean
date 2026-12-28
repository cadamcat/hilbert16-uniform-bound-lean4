import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedChangeStages
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedMatchedAdjustment
import Hilbert16.CleanRoom.Tools.CompletedPullbackRegimes
import Hilbert16.CleanRoom.Tools.CompletedReferenceSegment
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The completed active replay of a matched corrected chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The active segment of a matched chart whose last instruction is
an adjustment has an actual replay on its completed initial
references. The original start comparison, physical hits, complete
instruction list, reference order and exact reference agreement all
hold on the new chart. -/
theorem completed_reference_after_adjustment (B : Segment X I E) (hits : B.Hits)
    (chron : B.retention.chronological B.clock)
    (primitive : ∃ (g : Retention X.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ B.retention.sameInsertion g)
    (last : I.instructions[I.path.length-1]? = some .adjust)
    (calculus : Packages.FormulaPacketClosure source)
    (refs : Fin r ↪ Fin (I.n+I.k)) (added : References B refs) :
    ∃ (I' E' : Endpoint source) (C : Segment X I' E') (s t : ℕ → ℕ) (refs' : Fin r ↪ Fin (I'.n+I'.k)),
      StrictMono s ∧ StrictMono t ∧
      I.FieldsAt I' (B.atStart ∘ E.anchors.point ∘ s) (I.indexAt E B.earlier ∘ s) ∧
      C.Hits ∧ C.clock = B.index ∘ s ∧ C.index = B.index ∘ s ∘ t ∧
      HEq C.changes B.changes ∧ HEq C.input B.input ∧ HEq C.atStart B.atStart ∧
      HEq C.retention.position B.retention.position ∧ HEq C.oldFree B.oldFree ∧
      HEq refs' refs ∧ References C refs' ∧ E.SelectedFields E' (s ∘ t) ∧
      I'.AnchorsKept E' C.earlier ∧
      ∀ j ≤ B.changes.length, ∃ (y : ℕ → Space ((B.stage j).n+(B.stage j).k)) (u : ℕ → ℕ),
        (B.stage j).FieldsAt (C.stage j) y u ∧
        ∃ (h : I.Earlier (B.stage j)) (g : I'.Earlier (C.stage j)),
          HEq (I'.inputAt _ g) (I.inputAt _ h) := by
  obtain ⟨t,ht,regimes⟩ := E.common_pullback_regimes E.anchors
  have le : I.path.length ≤ E.path.length := by
    have eq := congrArg List.length B.expands
    simp only [Endpoint.instructions,List.length_map,List.length_append] at eq
    omega
  have reg : RegimeAt I.field.core (B.atStart ∘ E.anchors.point ∘ t) := by
    have move {U : Endpoint source} (eq : U=I) (h : U.Earlier E)
        (r : RegimeAt U.field.core (U.inputAt E h ∘ E.anchors.point ∘ t)) :
        RegimeAt I.field.core (B.atStart ∘ E.anchors.point ∘ t) := by
      subst U
      exact r
    exact move B.earlier.atStep_length (E.atStep_earlier _) (regimes I.path.length le)
  obtain ⟨I',u,p,hu,ref,start,node,free,ordinary⟩ := B.completed_start_last_adjustment hits chron primitive last t ht reg
  let s := t ∘ u
  have hs : StrictMono s := ht.comp hu
  have regs (j : ℕ) (hj : j ≤ E.path.length) : RegimeAt (E.atStep j).field.core
      ((E.atStep j).inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s) := by
    obtain ⟨W,eq⟩ := regimes j hj
    exact ⟨reindex W u hu,congrArg (· ∘ u) eq⟩
  obtain ⟨E',C,v,refs',hv,Ch,_,clock,idx,changes,input,map,position,oldFree,refsEq,added',sel,kept,stages⟩ :=
    B.completed_reference_on_start_with_maps hits calculus s hs regs ref p start node free ordinary refs added
  have changesStages := completed_change_stages (C := C) ref changes stages
  exact ⟨I',E',C,s,v,refs',hs,hv,ref,Ch,clock,idx,changes,input,map,position,oldFree,refsEq,added',sel,kept,changesStages⟩

#print axioms completed_reference_after_adjustment

end Hilbert16.CleanRoom.Segment
