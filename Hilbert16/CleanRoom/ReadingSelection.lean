import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.ReadingCut
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
/-! # The selected restriction as two chronological changes

A cofinal selection followed by restriction of the real product
does not change the independent input map. Its clock is the
original selection and both changes preserve all coordinates.
Source: `05-elimination.tex:35–58,233–245,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I : Endpoint source}
  (E : Endpoint source) {s : ℕ → ℕ} (hs : StrictMono s)
  {U : Set (Space E.n)} {W : Set (Space E.k)}
  (cut : Stage.cuttable E.slots U W)
  (points : ∀ a, E.anchors.point (s a) ∈ productSet U W)

namespace Endpoint

def selectedCut :=
  (E.history.subsequence s hs).narrow U W cut points

def readingSegment : Segment E E (E.selectedCut hs cut points).endpoint where
  retention := Retention.identity E
  clock := id
  initial := Or.inl ⟨rfl, HEq.rfl, rfl⟩
  earlier := (E.history.subsequence_earlier s hs).trans
    ((E.history.subsequence s hs).narrow_earlier U W cut points)
  sameFlag := rfl
  sameFree := rfl
  changes := [.select, .narrow U W]
  expands := by
    have eq := (E.history.subsequence s hs).narrow_instructions U W cut points
    rw [E.history.subsequence_instructions, List.append_assoc] at eq
    exact eq.symm

theorem readingSegment_maps :
    (E.readingSegment hs cut points).atStart = id ∧
    E.indexAt (E.selectedCut hs cut points).endpoint (E.readingSegment hs cut points).earlier = s := by
  let G := E.history.subsequence s hs
  have move := E.history.subsequence_earlier s hs
  have step := G.narrow_earlier U W cut points
  have last := (Endpoint.at_last_step (D := G.endpoint) (E := (G.narrow U W cut points).endpoint)
    (i := .narrow U W) (f := id) (s := id) rfl).choose_spec
  constructor
  · exact (Endpoint.inputAt_trans move step).trans (by
      rw [E.history.subsequence_inputAt s hs move, show G.endpoint.inputAt _ step = id from last.1]
      rfl)
  · exact (Endpoint.indexAt_trans move step).trans (by
      rw [E.history.subsequence_indexAt s hs move, show G.endpoint.indexAt _ step = id from last.2]
      rfl)

theorem readingSegment_exact (V : Segment X I E)
    (reads : ∀ x ∈ productSet U W, V.retention.reads (V.atStart x)) :
    let S := E.readingSegment hs cut points
    ∀ x ∈ (E.selectedCut hs cut points).endpoint.field.core.realDomain,
      (V.extend S).retention.reads ((V.extend S).atStart x) := by
  intro S x hx
  rw [V.extend_atStart S, Function.comp_apply,
    show S.atStart = id from (E.readingSegment_maps hs cut points).1]
  exact reads x hx

#print axioms readingSegment_maps
#print axioms readingSegment_exact

end Endpoint
end Hilbert16.CleanRoom
