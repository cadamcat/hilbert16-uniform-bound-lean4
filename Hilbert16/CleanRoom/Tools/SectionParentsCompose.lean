import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.RealizationSelectTail
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.UnboundedResponseMembers
/-! # Parents before the center sections through a realization

A block on a strict closed start without quiet stores which pairs the parents
before the center sections ends its start, at every such section, with a
restriction followed only by selections. So a strict closed realization of the
start whose chart does too pairs the parents before the center sections, as for
a block which retests the stages of its chart.
Source: `05-elimination.tex:233–262,383–401,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The block of a coarse family followed by a strict closed realization whose
chart ends with selections after its last restriction whenever the block start
does pairs the parents before the center sections. -/
theorem Retention.SectionParents.compose (solved : SolvedRoomCofinal source)
    {Z I V J : Endpoint source} {B : Segment Z I V}
    (parents : B.retention.SectionParents B.clock)
    (closed : B.retention.Closed B.clock) (quiet : B.retention.NoQuietStores)
    (p : Retention I J) {c : ℕ → ℕ} (through : p.ClosedThrough c true)
    (tailJ : Instruction.SelectTail I.instructions → Instruction.SelectTail J.instructions) :
    (B.retention.compose p).SectionParents (B.clock ∘ c) := by
  intro W J₀ sect pick tail steps only
  obtain ⟨_, _, _, _, _, sec₁, _, _, _, _, _, _, rest₁, steps₁, only₁⟩ := parents sect pick tail steps only
  have tailI : Instruction.SelectTail I.instructions := by
    rw [steps₁]
    exact Instruction.SelectTail.of_section sec₁ rest₁ only₁
  exact Retention.compose_sectionParents_of_tail solved closed quiet tailI p through tailJ sect pick tail
    steps only

#print axioms Retention.SectionParents.compose

end Hilbert16.CleanRoom
