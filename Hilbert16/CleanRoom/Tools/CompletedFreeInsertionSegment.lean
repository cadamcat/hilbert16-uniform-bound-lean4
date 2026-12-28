import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestAncestorClock
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CompletedRetestFreeChanges
import Hilbert16.CleanRoom.Tools.FreeInsertionChanges
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
/-! # The completed segment after a free insertion

An already retested segment can be read after a further free insertion.
The restart uses the completed composed retention and the active suffix
uses the actual regrouped instructions. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:233–269,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E J K : Endpoint source} {p : Retention E K} {q : Retention I J} {s u : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The matched starting receipt and the actual suffix form a segment.
The cofinal clock follows the original segment even when it already
started on a retested chart. -/
theorem chronological.free_insertion_segment (chron : p.chronological s) (B : Segment X I E)
    (later : J.Earlier K)
    (boundary : J.path.length + E.path.length = K.path.length + I.path.length)
    (ordinary : K.n = E.n) (stage : q.SameStage u)
    (start : (B.retention.compose q).LiteralStart (B.clock ∘ u)) :
    ∃ C : Segment X J K, C.retention = B.retention.compose q ∧ C.earlier = later ∧
      List.Forall₂ (FreeRetestedChange source) B.changes C.changes ∧
      ∀ᶠ i in atTop, C.index i = B.index (s i) := by
  let flags : K.m = J.m := later.current.choose
  let free : J.k = K.k := (Endpoint.inputAt_free later).choose
  have matched : List.Forall₂ (LiftedInstruction source 0 J.m J.k)
      (B.changes.flatMap Change.instructions) (K.instructions.drop J.path.length) := by
    have read := chron.lifted_suffix B boundary
    rwa [ordinary,Nat.sub_self,flags,← free] at read
  obtain ⟨cs,build,paired⟩ := Change.replay_free_insertion_list B.changes _ matched
  have expands : J.instructions ++ cs.flatMap Change.instructions = K.instructions := by
    rw [build,← later.instructions_eq,List.take_append_drop]
  let C : Segment X J K :=
    { retention := B.retention.compose q
      clock := B.clock ∘ u
      initial := start.starts
      earlier := later
      sameFlag := flags.symm
      sameFree := free
      changes := cs
      expands := expands }
  refine ⟨C,rfl,rfl,paired,?_⟩
  have time := Retention.SameStage.ancestor_clock stage chron.1 B.earlier later
  exact time.mono fun i eq => congrArg B.clock eq

#print axioms chronological.free_insertion_segment

end Hilbert16.CleanRoom.Retention
