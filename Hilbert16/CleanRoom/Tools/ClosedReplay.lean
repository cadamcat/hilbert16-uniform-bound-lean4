import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.ClosedGrouping
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageStart
/-! # Replaying a completed prefix on a closed start

A closed start of the end of a completed prefix contains, at the partner of the
start of the prefix, a closed start of that chart, and pairs the later old
operations with the later new ones. Each old change is replayed there with the
same literal operations, and quiet changes stand between them.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The old operations after the start of a prefix are those of its changes. -/
theorem _root_.Hilbert16.CleanRoom.Segment.suffix_instructions {X I E : Endpoint source}
    (B : Segment X I E) :
    (E.path.drop I.path.length).map Position.instruction = B.changes.flatMap Change.instructions := by
  have len : I.instructions.length = I.path.length := List.length_map ..
  rw [List.map_drop]
  change E.instructions.drop _ = _
  rw [← B.expands, ← len, List.drop_left]

/-- A completed prefix replayed on a closed start of its end: the start of the
prefix has a closed start at its partner, and the old changes are replayed
there with the same literal operations and quiet changes between.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,793–816`. -/
theorem Closed.replayed_segment {E K : Endpoint source} {p : Retention E K} {s : ℕ → ℕ}
    (here : p.FrontStage s) (pairs : ClosedPairs p s true true E.path K.path)
    {X I : Endpoint source} (B : Segment X I E) :
    ∃ (J : Endpoint source) (later : J.Earlier K) (q : Retention I J) (t : ℕ → ℕ),
      q.Closed t ∧ q.FrontRoom ∧ p.sameInsertion q ∧ p.SlotsAlong q ∧
      (∀ᶠ a in atTop, t (J.indexAt K later a) = I.indexAt E B.earlier (s a)) ∧
      (p.AlongFree fun z => q.project (J.inputAt K later z) = I.inputAt E B.earlier (p.project z)) ∧
      ∀ {u : ℕ → ℕ}, (B.retention.compose q).Starts (B.clock ∘ u) →
        ∃ C : Segment X J K, C.retention = B.retention.compose q ∧ C.clock = B.clock ∘ u ∧
          C.earlier = later ∧
          PairedPaths (fun c d => LiftedRetestedChange source (K.n-E.n) c d ∧
            LiftedResidual (K.n-E.n) q.free c d ∧ LiftedPromotion q.free c d) Change.Quiet
            B.changes C.changes := by
  obtain ⟨J, later, q, t, closed, room, ins, slots, clock, maps, suffix, _⟩ :=
    Closed.ancestor here pairs B.earlier
  have aligned := suffix.aligned_suffix later B.changes B.suffix_instructions
  exact ⟨J, later, q, t, closed, room, ins, slots, clock, maps,
    fun start => replayed_aligned_segment B later q start aligned⟩

#print axioms Segment.suffix_instructions
#print axioms Closed.replayed_segment

end Hilbert16.CleanRoom.Retention
