import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ControlledPacketStartRestriction
import Hilbert16.Blueprint.Pending.DifferentiatedBoundsStartRestriction
import Hilbert16.Blueprint.Pending.LabelGrowthStartRestriction
import Hilbert16.Blueprint.Pending.PacketEvaluationStartRestriction
import Hilbert16.Blueprint.Pending.UniformBoundsStartRestriction
import Hilbert16.Blueprint.Systems
/-! # Later angular starts for packet data -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Assemble start restriction before extending any passive ordinary inputs.
For each request choose the controlled-family witness, then evaluation witnesses
member by member, then the uniform and differentiated witnesses. The growth
field is labelGrowth_startRestriction at the retained evaluations.
Source: 03-separation.tex:108–112; 04-calculus.tex:46–77,1089–1144. -/
theorem packet_start_restriction_proof (C : PacketCore Tag F n b) :
    PacketStartRestrictionStatement C := by
  intro R ι A E B s a hs ha hback
  obtain ⟨Q⟩ := controlledPacket_startRestriction_exists A s a hs ha hback
  have hEval (i : ι) :
      ∃ E' : PacketEvaluation C (Q.family.test i),
        PacketStartEvaluationAgreement (E i) E' :=
    packetEvaluation_startRestriction_exists (Q.tests i) (E i)
  choose E' agree using hEval
  obtain ⟨V⟩ := uniformBounds_startRestriction_exists Q hs ha E' agree B.toUniformPacketBounds
  obtain ⟨D⟩ := differentiatedBounds_startRestriction_exists ha agree B V
  refine ⟨Q, E', agree, V, D, ?_⟩
  intro L K growth
  exact labelGrowth_startRestriction Q ha agree L K growth

end Hilbert16.Blueprint
