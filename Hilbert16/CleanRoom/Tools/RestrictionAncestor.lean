import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
/-! # The corresponding ancestor of an exact retested chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y J : Endpoint source}
  {p : Retention Y J} {s : ℕ → ℕ}

/-- The matched operation list identifies the actual corresponding
ancestor and its retained comparison on the final selected anchors. -/
theorem chronological.ancestor (chron : p.chronological s) (h : X.Earlier Y) :
    ∃ (I : Endpoint source) (before : I.Earlier J) (q : Retention X I) (t : ℕ → ℕ),
      q.SameStage t ∧ p.sameInsertion q ∧
      (∀ᶠ a in atTop, t (I.indexAt J before a) = X.indexAt Y h (s a)) ∧
      ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (J.anchors.point a),
        q.project (I.inputAt J before x) = X.inputAt Y h (p.project x) := by
  rcases h with rfl | ⟨old,mem,rfl⟩
  · have e' : J.Earlier J := Or.inl rfl
    refine ⟨J,e',p,s,chron.1, ⟨HEq.rfl,HEq.rfl,chron.2.1,rfl⟩, ?_, ?_⟩
    · simp [Endpoint.indexAt]
    · simp [Endpoint.inputAt]
  obtain ⟨_,_,skip,_,_,steps⟩ := chron
  obtain ⟨i,hi,hold⟩ := List.mem_iff_getElem.mp mem
  have rel := List.forall₂_iff_get.mp steps
  have hi' : i < (J.path.drop skip).length := rel.1 ▸ hi
  let new := (J.path.drop skip)[i]'hi'
  obtain ⟨q,t,same,insertion,_,clock,maps⟩ := rel.2 i hi hi'
  have present : new ∈ J.path := List.mem_of_mem_drop (List.getElem_mem hi')
  let before := Endpoint.before_earlier present
  subst old
  refine ⟨new.before,before,q,t,same,insertion,?_,?_⟩
  · rw [Endpoint.indexAt_before present, Endpoint.indexAt_before mem]
    exact clock
  · rw [Endpoint.inputAt_before present, Endpoint.inputAt_before mem]
    exact maps

#print axioms chronological.ancestor

end Hilbert16.CleanRoom.Retention
