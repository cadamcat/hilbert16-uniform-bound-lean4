import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedReplayHits
import Hilbert16.CleanRoom.Tools.ExactPrependThickness
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # Exact hits on the retested calibrated chart

Replay the calibrated prefix with its actual stores and take a common
product cut on which the old input map is exact. The cut preserves the
power room at the selected width. Source: `05-elimination.tex:383–401,792–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y K : Endpoint source}

/-- The selected common product cut of a completed calibrated replay keeps
its exact input map, the added positions and the terminal power room. -/
theorem completed_calibration_replay (B : Segment X X Y) (p : Retention Y K)
    (plain : B.Plain) (hits : B.Hits) (active : 0 < B.shape.length)
    (valid : ∀ j c, B.changes[j]? = some c → B.validChange j c)
    {s : ℕ → ℕ} (chron : p.chronological s)
    (primitive : ∃ (g : Retention Y.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    ∃ (I : Endpoint source) (C : Segment X I K)
      (t : ℕ → ℕ) (ht : StrictMono t) (O : Set (Space K.n)) (F : Set (Space K.k))
      (cut : Stage.cuttable K.slots O F) (keep : ∀ a, K.anchors.point (t a) ∈ productSet O F),
      let E := (K.selectedCut ht cut keep).endpoint
      ∃ (S : Segment Y K E),
      let Q := C.extend S.suffix
      0 < C.shape.length ∧ (∀ j c, C.changes[j]? = some c → C.validChange j c) ∧
      (∀ j ∉ range p.position, ∃ l ∉ range C.retention.position,
        Change.preserves C.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j)) ∧
      p.sameInsertion C.retention ∧ S.retention = p ∧ S.clock = s ∧ S.Hits ∧ S.atStart = id ∧
      S.index = s ∘ t ∧ S.changes = [.select,.narrow O F] ∧ Q.Hits ∧
      Q.index = B.index ∘ S.index ∧
      (∀ᶠ a in atTop, S.input (E.anchors.point a) = Y.anchors.point (S.index a)) ∧
      (∀ x ∈ E.field.core.realDomain, Q.input x = B.input (S.input x)) ∧
      (∀ {pw : ℕ} {ρ : ℕ → ℝ}, (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn K.anchors.point ρ pw (frozenSlice p.free K.anchors.point) K.field.core.realDomain →
        RoomIn E.anchors.point (ρ ∘ t) pw (frozenSlice S.retention.free E.anchors.point)
          E.field.core.realDomain) := by
  obtain ⟨I,C,activeC,validC,positions,compare,clock,ins,literal⟩ :=
    replay_plain_calibration_retained B p plain active valid chron primitive
  obtain ⟨t,ht,O,F,cut,keep,S,same,time,hitS,start,index,steps,hitQ,matchClock,actual,room⟩ :=
    B.completed_replay_hits_with_cut_and_clock plain hits C p s chron primitive ins literal.count clock compare
  exact ⟨I,C,t,ht,O,F,cut,keep,S,activeC,validC,positions,ins,same,time,hitS,start,index,steps,hitQ,matchClock,Eventually.of_forall hitS.exact_hit,actual,room⟩

#print axioms completed_calibration_replay

end Hilbert16.CleanRoom.InductionCases
