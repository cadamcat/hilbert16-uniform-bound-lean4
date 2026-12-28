import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ContinuationNewCertification
import Hilbert16.CleanRoom.Tools.JointLawCarriedReplies
/-! # The common marked continuation of two certifications of one frame -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Changing the certificate production of a frame over its original plan and histories
changes just that production in the frame datum. Its ordinary chart and planned evaluations are fixed. -/
theorem packetDatumOnCarriedHistories_withAnchorProduction (chart : FamilyCarrier C) (regime : PacketRegimeWitness C)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (ordinary : ∀ R t, (fun j => (t j : ℂ)) ∈ (plan R).working.ordinary.larger → t ∈ C.ordinaryDomain)
    (order : ℕ) (coherence : PacketCoherence C order plan) (V : PacketAvailability C plan)
    (U U' : UniformForwardAnchorProduction C plan V) (growth : PacketRequest m n k b → ℝ)
    (fixedGrowth : U.growthBound = growth) (fixedGrowth' : U'.growthBound = growth)
    (replies : CarriedPlannedReplies chart plan growth) :
    PacketData.withAnchorProduction
      (packetDatumOnCarriedHistories chart regime plan ordinary order coherence V U growth fixedGrowth replies) U' (fixedGrowth'.trans fixedGrowth.symm) =
      packetDatumOnCarriedHistories chart regime plan ordinary order coherence V U' growth fixedGrowth' replies := by
  rfl

#print axioms packetDatumOnCarriedHistories_withAnchorProduction

end Hilbert16.CleanRoom.JointGrowth
