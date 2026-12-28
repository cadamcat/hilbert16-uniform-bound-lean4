import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ComparedHistorySolve
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.ComparedHistorySuffix
import Hilbert16.CleanRoom.Tools.SelectedComparedFields
import Hilbert16.CleanRoom.Tools.SelectedHistoryDrop
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedMatchedStart
/-! # Exact active instructions on a selected matched start -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I I' E V : Endpoint source} {p : Retention X I'} {clock : ℕ → ℕ}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The extra domain selections in a corresponding replay can all be
absorbed into the genuinely matched start. The resulting active
history has exactly the old literal instructions, a corresponding
completed field, and the same comparison of calculated input maps. -/
theorem Earlier.coalesce_compared_replay (h : I.Earlier E) (g : I'.Earlier V)
    (chron : p.chronological clock)
    (primitive : ∃ (q : Retention X.first I'.first) (u : ℕ → ℕ), q.Primitive u ∧ p.sameInsertion q)
    (t v : ℕ → ℕ) (hv : StrictMono v)
    (start : I.ComparedFieldsAt I' (I.inputAt E h ∘ E.anchors.point ∘ t) (I.indexAt E h ∘ t))
    (last : E.ComparedFieldsAt V (E.anchors.point ∘ (t ∘ v)) (t ∘ v))
    (steps : List Instruction) (list : V.instructions = I'.instructions ++ steps)
    (expansion : SelectExpanded (E.instructions.drop I.path.length) steps)
    (map : InputMapsAlong h g) (tick : I'.indexAt V g = v) :
    ∃ (J D : Endpoint source) (q : Retention X J) (e : J.Earlier D) (s w : ℕ → ℕ),
      StrictMono s ∧ StrictMono w ∧ q.LiteralStart (clock ∘ s) ∧
      I.ComparedFieldsAt J (I.inputAt E h ∘ E.anchors.point ∘ (t ∘ s))
        (I.indexAt E h ∘ (t ∘ s)) ∧
      E.ComparedFieldsAt D (E.anchors.point ∘ (t ∘ s ∘ w)) (t ∘ s ∘ w) ∧
      D.instructions = J.instructions ++ E.instructions.drop I.path.length ∧
      InputMapsAlong h e ∧ J.indexAt D e = w ∧
      HEq q.node p.node ∧ HEq q.free p.free ∧ HEq q.ordinary p.ordinary := by
  obtain ⟨J,a,q,ha,selected,matched,node,free,ordinary,_,_⟩ := chron.selectedStart primitive v hv
  have ref : I'.SelectedFields J (I'.indexAt V g ∘ a) := by rwa [tick]
  obtain ⟨D,e,w,hw,final,instructions,same,tick'⟩ := g.replay_drop_selections
    (E.instructions.drop I.path.length) steps expansion.drop list a ha ref
  refine ⟨J,D,q,e,v ∘ a,w,hv.comp ha,hw,matched,start.select selected,?_,instructions,
    map.selectedCopies selected final same,tick',node,free,ordinary⟩
  exact last.select final

#print axioms Earlier.coalesce_compared_replay

end Hilbert16.CleanRoom.Endpoint
