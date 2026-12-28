import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectAdjustment
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.TrackedRegime
/-! # Reanchoring a regular chart at the selected physical points -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {W Z : Endpoint source}

/-- Physical points which track the earlier chart on the actual
completed clock and retain the original independent free inputs
give a legal adjustment of a selected earlier chart. The fields
and old input map are unchanged, and the prescribed physical
reference tests hold at every new anchor. -/
theorem Earlier.physical_reanchor (h : W.Earlier Z)
    {x : ℕ → Space (W.n+W.k)} (track : Tracks W.anchors.point W.b x (W.indexAt Z h))
    (inside : ∀ᶠ i in atTop, x i ∈ W.field.core.realDomain)
    (fixed : ∀ᶠ i in atTop, ∀ j, x i (Fin.natAdd W.n (W.oldFree j)) =
      W.anchors.point (W.indexAt Z h i) (Fin.natAdd W.n (W.oldFree j)))
    {test : ℕ → Prop} (condition : ∀ᶠ i in atTop, test i) :
    ∃ (s : ℕ → ℕ) (B' : PacketRegimeWitness W.field.core)
      (H' : StageHistory source W.slots B') (S : Segment W W H'.endpoint),
      StrictMono s ∧ S.Plain ∧ S.changes = [.select,.select,.adjust] ∧
      B'.point = x ∘ s ∧ W.inputAt H'.endpoint S.earlier = id ∧
      W.indexAt H'.endpoint S.earlier = W.indexAt Z h ∘ s ∧ ∀ i, test (s i) := by
  let t := W.indexAt Z h
  have ht := Endpoint.indexAt_strictMono h
  let G := W.history.subsequence t ht
  have tr : Tracks G.endpoint.anchors.point W.b x id := by
    refine ⟨tendsto_id,track.2.1,?_⟩
    intro ε hε
    exact track.2.2 ε hε
  obtain ⟨s,B',H',S,hs,points,plain,changes,index,input,good,_⟩ :=
    G.select_adjustment_path tr condition inside fixed
  let Q : Segment W W G.endpoint := Segment.selectPrefix W t ht
  let V : Segment W W H'.endpoint := Q.extend S
  refine ⟨s,B',H',V,hs,⟨rfl,rfl⟩,?_,points,?_,?_,good⟩
  · change (Q.extend S).changes = _
    rw [Segment.extend_changes,changes]
    rfl
  · change W.inputAt H'.endpoint (Q.earlier.trans S.earlier) = id
    have read : W.inputAt G.endpoint Q.earlier = id := W.history.subsequence_inputAt t ht Q.earlier
    rw [Endpoint.inputAt_trans Q.earlier S.earlier,input,read]
    rfl
  · change W.indexAt H'.endpoint (Q.earlier.trans S.earlier) = t ∘ s
    have read : W.indexAt G.endpoint Q.earlier = t := W.history.subsequence_indexAt t ht Q.earlier
    rw [Endpoint.indexAt_trans Q.earlier S.earlier,index,read]

#print axioms Earlier.physical_reanchor

end Hilbert16.CleanRoom.Endpoint
