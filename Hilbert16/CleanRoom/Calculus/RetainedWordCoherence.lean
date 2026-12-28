import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
/-! # Coherence of the packets of derivative words -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- One coherence order serves the packets of all derivative words.
The empty word uses the coherence of the original packet. Nonempty
words use the injective primitive lift of the kept derivative.
Source: `04-calculus.tex:95–109,223–241,356–402`. -/
theorem retainedWordPacket_coherence (hm : 0 < m) (D : PacketData C) {order : ℕ}
    (root : ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R,
      PacketCoherence C order plan)
    (word : List (ComplexDerivativeSlot (n + k)))
    (plan : ∀ R : PacketRequest m n k b,
      PlannedPacketRequest (retainedWordPacket hm C D word).1 R) :
    PacketCoherence (retainedWordPacket hm C D word).1 order plan := by
  cases word with
  | nil => exact root plan
  | cons slot word => exact coherence_of_injective_lift _ Function.injective_id plan

#print axioms retainedWordPacket_coherence

end Hilbert16.CleanRoom.JointGrowth
