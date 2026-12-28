import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.SectionBounds
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryProducers.SectionFamily
import Hilbert16.OrdinaryProducers.SectionRequest
/-! # Planned responses along the ordinary zero section -/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Hilbert16.Blueprint

variable {n k : ℕ}

/- Source: 04-calculus.tex:46–77,108–122.
Apply D.planned_response to thickenPacketRequest R and pushControlledTests A.
The comparison premise is definitionally hcovers, the room premise is hrooms. Supply the retained flag
evaluations (pushPacketEvaluation (E i)).flag, then package the response in
Nonempty. PacketResponse abbreviates FlagPacketResponse on those flags.
No constants, tests, evaluation formulas or selected truncations change. -/
/-- The old estimates apply to a pushed family of the thickened request.
Source: 04-calculus.tex:46–77,108–122. -/
theorem pushed_family_response {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0} (D : PacketData C)
    (R : PacketRequest m n k (0 : Space n)) {ι : Type}
    (A : ControlledPacketTests F (0 : Space n)
      (pullbackPacketRequest ((D.plan (thickenPacketRequest R)).working)) ι)
    (hcovers : A.Covers (D.plan (thickenPacketRequest R)).comparisons)
    (hrooms : D.familyRooms (thickenPacketRequest R) ι (pushControlledTests A))
    (E : ∀ i, PacketEvaluation (pullbackCore C) (A.test i)) :
    Nonempty (PacketResponse (pushControlledTests A)
      (fun i => pushPacketEvaluation (E i))) := by
  exact ⟨D.planned_response (thickenPacketRequest R) ι (pushControlledTests A)
    hcovers hrooms (fun i => (pushPacketEvaluation (E i)).flag)⟩

end Hilbert16.OrdinaryProducers
