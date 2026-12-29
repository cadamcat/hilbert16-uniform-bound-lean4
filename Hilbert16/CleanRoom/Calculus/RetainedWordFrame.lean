import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrictRefl
/-! # The common frame of a retained derivative word

The derivative restrictions keep the chart's served real room, marks and side
power. Source: `04-calculus.tex:223–241,356–402,623–652`.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.EliminationCharts

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The selected word restricts the original core. -/
def retainedWordRestriction (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C) :
    ∀ w : List (ComplexDerivativeSlot (n + k)), PacketRestriction C (retainedWordPacket hm C D w).1
  | [] => PacketRestriction.refl C
  | slot :: w => packetRestriction_comp (retainedWordRestriction hm C D w)
      (retainedKept hm (retainedWordPacket hm C D w).1 (retainedWordPacket hm C D w).2 slot).restriction

end Hilbert16.CleanRoom.JointGrowth
