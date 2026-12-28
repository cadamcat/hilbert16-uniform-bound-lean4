import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.RetainedDependentListItems
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
/-! # Held demands of independent derivatives

The derivative reads the finite items of its actual operand map.
Source: `03-separation.tex:132–147,191–205`, `04-calculus.tex:291–313,356–402`. -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Blueprint Hilbert16.RetestCompatibility.DerivativePassive JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem preparedOperands (C : PacketCore Tag F n b) : DerivativeRule.PreparedOperands C := by
  intro P D slot
  exact (DerivativeRule.retainedOperandMap (slot := slot)
    (retainedDependent_listItemsRead P.core D)).map.prepare_held

#print axioms preparedOperands

end Hilbert16.CleanRoom.Route
