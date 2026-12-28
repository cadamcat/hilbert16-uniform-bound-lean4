import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ComparedHistorySolve
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.CompletedComparedCoalescence
import Hilbert16.CleanRoom.Tools.MarkedComparedReplay
import Hilbert16.CleanRoom.Tools.MarkedDropReplay
import Hilbert16.CleanRoom.Tools.MarkedSelectionExpansion
import Hilbert16.CleanRoom.Tools.SelectedComparedFields
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedMatchedStart
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # The corresponding stage receipts after selection coalescence -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I I' E V : Endpoint source} {p : Retention X I'} {clock : ℕ → ℕ}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Coalescing the intermediate selections into the genuine matched
start retains every corresponding actual field and old admitted
reference regime at the boundaries of the literal new active list. -/
theorem Earlier.coalesce_compared_marked_with_tracking_and_first (h : I.Earlier E) (g : I'.Earlier V)
    (chron : p.chronological clock)
    (primitive : ∃ (q : Retention X.first I'.first) (u : ℕ → ℕ), q.Primitive u ∧ p.sameInsertion q)
    (t v : ℕ → ℕ) (hv : StrictMono v)
    (start : I.ComparedFieldsAt I' (I.inputAt E h ∘ E.anchors.point ∘ t) (I.indexAt E h ∘ t))
    (last : E.ComparedFieldsAt V (E.anchors.point ∘ (t ∘ v)) (t ∘ v))
    (steps : List Instruction) (pos : ℕ → ℕ) (list : V.instructions = I'.instructions ++ steps)
    (expansion : MarkedExpansion (E.instructions.drop I.path.length) steps pos)
    (map : InputMapsAlong h g) (tick : I'.indexAt V g = v)
    (stages : ∀ j ≤ (E.instructions.drop I.path.length).length, ∃ (s : ℕ → ℕ), StrictMono s ∧
      let U := E.atStep (I.path.length+j)
      let x := U.inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s
      U.ComparedFieldsAt (V.atStep (I'.path.length+pos j)) x (U.indexAt E (E.atStep_earlier _) ∘ s) ∧
      RegimeAt U.field.core x) :
    ∃ (J D : Endpoint source) (q : Retention X J) (e : J.Earlier D) (s w : ℕ → ℕ),
      StrictMono s ∧ StrictMono w ∧ q.LiteralStart (clock ∘ s) ∧
      I.ComparedFieldsAt J (I.inputAt E h ∘ E.anchors.point ∘ (t ∘ s))
        (I.indexAt E h ∘ (t ∘ s)) ∧
      E.ComparedFieldsAt D (E.anchors.point ∘ (t ∘ s ∘ w)) (t ∘ s ∘ w) ∧
      D.instructions = J.instructions ++ E.instructions.drop I.path.length ∧
      InputMapsAlong h e ∧ J.indexAt D e = w ∧
      HEq q.node p.node ∧ HEq q.free p.free ∧ HEq q.ordinary p.ordinary ∧ J.first = I'.first ∧
      ∀ j ≤ (E.instructions.drop I.path.length).length,
        let U := E.atStep (I.path.length+j)
        ∃ (y : ℕ → Space (U.n+U.k)) (u : ℕ → ℕ),
          U.ComparedFieldsAt (D.atStep (J.path.length+j)) y u ∧ RegimeAt U.field.core y ∧
          StrictMono u ∧ Tracks U.anchors.point U.b y u ∧
          ∃ a : ℕ → ℕ, StrictMono a ∧ y = U.inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ a := by
  obtain ⟨J,a,q,ha,selected,matched,node,free,ordinary,_,_,first⟩ := chron.selectedStart_with_first primitive v hv
  have ref : I'.SelectedFields J (I'.indexAt V g ∘ a) := by rwa [tick]
  obtain ⟨D,e,w,hw,final,instructions,same,tick',stages'⟩ := g.replay_drop_marked
    (E.instructions.drop I.path.length) steps pos expansion list a ha ref
  refine ⟨J,D,q,e,v ∘ a,w,hv.comp ha,hw,matched,start.select selected,last.select final,
    instructions,map.selectedCopies selected final same,tick',node,free,ordinary,first,?_⟩
  intro j hj
  obtain ⟨s,hs,comparison,regime⟩ := stages j hj
  obtain ⟨u,hu,copy⟩ := stages' j hj
  obtain ⟨W,read⟩ := regime
  let U := E.atStep (I.path.length+j)
  let earlier : U.Earlier E := E.atStep_earlier _
  have track := earlier.tracks_anchors
  have strict := (Endpoint.indexAt_strictMono earlier).comp (hs.comp hu)
  have near : Tracks U.anchors.point U.b
      ((U.inputAt E earlier ∘ E.anchors.point) ∘ (s ∘ u)) (U.indexAt E earlier ∘ (s ∘ u)) :=
    ⟨track.1.comp (hs.comp hu).tendsto_atTop,track.2.1.comp (hs.comp hu).tendsto_atTop,
      fun ε he => (hs.comp hu).tendsto_atTop.eventually (track.2.2 ε he)⟩
  exact ⟨_,_,comparison.select copy,⟨reindex W u hu,congrArg (· ∘ u) read⟩,strict,near,s ∘ u,hs.comp hu,rfl⟩


set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Coalescing the intermediate selections into the genuine matched
start retains every corresponding actual field and old admitted
reference regime at the boundaries of the literal new active list. -/
theorem Earlier.coalesce_compared_marked_with_tracking (h : I.Earlier E) (g : I'.Earlier V)
    (chron : p.chronological clock)
    (primitive : ∃ (q : Retention X.first I'.first) (u : ℕ → ℕ), q.Primitive u ∧ p.sameInsertion q)
    (t v : ℕ → ℕ) (hv : StrictMono v)
    (start : I.ComparedFieldsAt I' (I.inputAt E h ∘ E.anchors.point ∘ t) (I.indexAt E h ∘ t))
    (last : E.ComparedFieldsAt V (E.anchors.point ∘ (t ∘ v)) (t ∘ v))
    (steps : List Instruction) (pos : ℕ → ℕ) (list : V.instructions = I'.instructions ++ steps)
    (expansion : MarkedExpansion (E.instructions.drop I.path.length) steps pos)
    (map : InputMapsAlong h g) (tick : I'.indexAt V g = v)
    (stages : ∀ j ≤ (E.instructions.drop I.path.length).length, ∃ (s : ℕ → ℕ), StrictMono s ∧
      let U := E.atStep (I.path.length+j)
      let x := U.inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s
      U.ComparedFieldsAt (V.atStep (I'.path.length+pos j)) x (U.indexAt E (E.atStep_earlier _) ∘ s) ∧
      RegimeAt U.field.core x) :
    ∃ (J D : Endpoint source) (q : Retention X J) (e : J.Earlier D) (s w : ℕ → ℕ),
      StrictMono s ∧ StrictMono w ∧ q.LiteralStart (clock ∘ s) ∧
      I.ComparedFieldsAt J (I.inputAt E h ∘ E.anchors.point ∘ (t ∘ s))
        (I.indexAt E h ∘ (t ∘ s)) ∧
      E.ComparedFieldsAt D (E.anchors.point ∘ (t ∘ s ∘ w)) (t ∘ s ∘ w) ∧
      D.instructions = J.instructions ++ E.instructions.drop I.path.length ∧
      InputMapsAlong h e ∧ J.indexAt D e = w ∧
      HEq q.node p.node ∧ HEq q.free p.free ∧ HEq q.ordinary p.ordinary ∧
      ∀ j ≤ (E.instructions.drop I.path.length).length,
        let U := E.atStep (I.path.length+j)
        ∃ (y : ℕ → Space (U.n+U.k)) (u : ℕ → ℕ),
          U.ComparedFieldsAt (D.atStep (J.path.length+j)) y u ∧ RegimeAt U.field.core y ∧
          StrictMono u ∧ Tracks U.anchors.point U.b y u ∧
          ∃ a : ℕ → ℕ, StrictMono a ∧ y = U.inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ a := by
  obtain ⟨J,D,q,e,s,w,hs,hw,matched,first,last,list',map',time,node,free,ordinary,_,stages'⟩ :=
    h.coalesce_compared_marked_with_tracking_and_first g chron primitive t v hv start last steps pos list expansion map tick stages
  exact ⟨J,D,q,e,s,w,hs,hw,matched,first,last,list',map',time,node,free,ordinary,stages'⟩

#print axioms Earlier.coalesce_compared_marked_with_tracking_and_first

/-- The corresponding grouped stages, without the extra tracking
receipts. -/
theorem Earlier.coalesce_compared_marked (h : I.Earlier E) (g : I'.Earlier V)
    (chron : p.chronological clock)
    (primitive : ∃ (q : Retention X.first I'.first) (u : ℕ → ℕ), q.Primitive u ∧ p.sameInsertion q)
    (t v : ℕ → ℕ) (hv : StrictMono v)
    (start : I.ComparedFieldsAt I' (I.inputAt E h ∘ E.anchors.point ∘ t) (I.indexAt E h ∘ t))
    (last : E.ComparedFieldsAt V (E.anchors.point ∘ (t ∘ v)) (t ∘ v))
    (steps : List Instruction) (pos : ℕ → ℕ) (list : V.instructions = I'.instructions ++ steps)
    (expansion : MarkedExpansion (E.instructions.drop I.path.length) steps pos)
    (map : InputMapsAlong h g) (tick : I'.indexAt V g = v)
    (stages : ∀ j ≤ (E.instructions.drop I.path.length).length, ∃ (s : ℕ → ℕ), StrictMono s ∧
      let U := E.atStep (I.path.length+j)
      let x := U.inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s
      U.ComparedFieldsAt (V.atStep (I'.path.length+pos j)) x (U.indexAt E (E.atStep_earlier _) ∘ s) ∧
      RegimeAt U.field.core x) :
    ∃ (J D : Endpoint source) (q : Retention X J) (e : J.Earlier D) (s w : ℕ → ℕ),
      StrictMono s ∧ StrictMono w ∧ q.LiteralStart (clock ∘ s) ∧
      I.ComparedFieldsAt J (I.inputAt E h ∘ E.anchors.point ∘ (t ∘ s))
        (I.indexAt E h ∘ (t ∘ s)) ∧
      E.ComparedFieldsAt D (E.anchors.point ∘ (t ∘ s ∘ w)) (t ∘ s ∘ w) ∧
      D.instructions = J.instructions ++ E.instructions.drop I.path.length ∧
      InputMapsAlong h e ∧ J.indexAt D e = w ∧
      HEq q.node p.node ∧ HEq q.free p.free ∧ HEq q.ordinary p.ordinary ∧
      ∀ j ≤ (E.instructions.drop I.path.length).length,
        let U := E.atStep (I.path.length+j)
        ∃ (y : ℕ → Space (U.n+U.k)) (u : ℕ → ℕ),
          U.ComparedFieldsAt (D.atStep (J.path.length+j)) y u ∧ RegimeAt U.field.core y := by
  obtain ⟨J,D,q,e,s,w,hs,hw,matched,first,last,list',map',time,node,free,ordinary,stages'⟩ :=
    h.coalesce_compared_marked_with_tracking g chron primitive t v hv start last steps pos list expansion map tick stages
  exact ⟨J,D,q,e,s,w,hs,hw,matched,first,last,list',map',time,node,free,ordinary,fun j hj => by
    obtain ⟨y,u,receipt,regime,_,_,_⟩ := stages' j hj
    exact ⟨y,u,receipt,regime⟩⟩

#print axioms Earlier.coalesce_compared_marked_with_tracking
#print axioms Earlier.coalesce_compared_marked

end Hilbert16.CleanRoom.Endpoint
