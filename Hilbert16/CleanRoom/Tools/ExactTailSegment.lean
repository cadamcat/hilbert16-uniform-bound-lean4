import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StepSegments
/-! # Exact hits on the tail of a plain continuation

A regular implicit replacement carries the actual anchors to their
old inputs eventually. Taking that tail leaves the coordinate map
and all ordinary changes fixed. Source: `05-elimination.tex:43–58,383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X V : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- The selected tail has all exact hits, with no change to the input
map and precisely the composed anchor clock. -/
theorem exact_tail (C : Segment X X V) (plain : C.Plain)
    (kept : X.AnchorsKept V C.earlier) :
    ∃ (s : ℕ → ℕ) (hs : StrictMono s) (S : Segment V V (V.select s hs)),
      S.Plain ∧ S.changes = [.select] ∧
      S.input = id ∧ S.index = s ∧
      (C.extend S).Hits ∧ (C.extend S).input = C.input ∧
      (C.extend S).index = C.index ∘ s := by
  obtain ⟨N,tail⟩ := eventually_atTop.mp kept
  let s := fun a => a + N
  have hs : StrictMono s := fun _ _ hab => Nat.add_lt_add_right hab _
  let W := V.select s hs
  let h : V.Earlier W := V.history.subsequence_earlier s hs
  let S := Segment.single h rfl rfl .select (V.history.subsequence_instructions s hs).symm
  have plainS : S.Plain := ⟨rfl,rfl⟩
  have inputS : S.input = id := by
    rw [plainS.input]
    exact V.history.subsequence_inputAt s hs h
  have indexS : S.index = s := by
    rw [plainS.index]
    exact V.history.subsequence_indexAt s hs h
  have input : (C.extend S).input = C.input := by
    rw [Segment.extend_input, ← plainS.input,inputS,Function.comp_id]
  have index : (C.extend S).index = C.index ∘ s := by
    rw [Segment.extend_index, ← plainS.index,indexS]
  have whole : (C.extend S).Plain := plain
  refine ⟨s,hs,S,plainS,rfl,inputS,indexS,whole.hits ?_,input,index⟩
  intro a
  rw [input,index,Function.comp_apply,plain.input,plain.index]
  exact tail (s a) (Nat.le_add_left _ _)

#print axioms exact_tail

end Hilbert16.CleanRoom.Segment
