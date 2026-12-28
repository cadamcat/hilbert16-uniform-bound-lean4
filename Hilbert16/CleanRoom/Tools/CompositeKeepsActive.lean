import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompositePendingFloor
import Hilbert16.CleanRoom.Tools.QuietPreludeCompose
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The active boundary of the whole measured history

The actual matched active block precedes the lifted suffix. Its
retained inputs and original clock are preserved. The pending
permissions are tested at every actual structural operation of
the suffix, and its first thickness is at the same width as the
original realization. Source: `05-elimination.tex:636–673,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I V J K E : Endpoint source} {p : Retention I J} {s : ℕ → ℕ}
  {plan : List (PendingStep I.m I.k)} {w : StageWidth J} {v : StageWidth K}
  (B : Segment X I V) (G : Segment X J K) (S : Segment Y K E)

/-- The exact active replay and the prescribed actual suffix
assemble the active-boundary test of the composite chart. -/
theorem keepsActive_of_matched_prefix (quiet : G.QuietPrelude B.changes.length G.changes.length)
    (clock : G.clock=B.clock ∘ s)
    (node : ∀ i, G.retention.node i=p.node (B.retention.node i))
    (free : ∀ i, G.retention.free i=p.free (B.retention.free i))
    (ordinary : ∀ i, G.retention.ordinary i=p.ordinary (B.retention.ordinary i))
    (slots : ∀ i, G.retention.slot i = p.slot (B.retention.slot i))
    (g : Retention V (G.stage B.changes.length)) (sub : ℕ → ℕ) (start : g.Starts sub)
    (gn : HEq g.node p.node) (gf : HEq g.free p.free)
    (names : ∀ j : Fin (I.d+1),
      (g.slot (Fin.castLE (Nat.succ_le_succ B.earlier.d_le) j)).val = (p.slot j).val)
    (permits : List.Forall₂ (PendingStep.permits p w) plan
      ((S.changes.map (Change.cast G.sameFlag.symm G.sameFree.symm)).filterMap Change.shape))
    (localPending : PendingFloor S v 0)
    (width : EqOn (v.current K) (w.current J ∘ G.atStart) K.field.core.realDomain) :
    KeepsActive B plan p s w (G.extend S.suffix) := by
  let Q := G.extend S.suffix
  have pending := localPending.prepend G S width
  refine ⟨clock,node,free,ordinary,slots,?_⟩
  apply (G.stage B.changes.length).reached
  refine ⟨G.earlier_stage _,(G.stage_earlier _).trans S.earlier,g,sub,start,gn,gf,names,?_,G.changes.length,quiet.extend S.suffix,?_,pending⟩
  · exact (G.extend_stage S.suffix quiet.1).symm
  · rw [G.extend_changes,List.drop_left]
    exact permits

#print axioms keepsActive_of_matched_prefix

end Hilbert16.CleanRoom.Segment
