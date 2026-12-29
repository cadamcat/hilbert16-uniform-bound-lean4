import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.ScheduledMatchingClosure
/-! # The retained derivative at matching cuts

The derivative is evaluated with the same preparation, growth
price and cutoff jets. For the closure of its own demands we take
only the uses of the actual truncations.
Source: `03-separation.tex:91–112,132–147,191–205,1146–1162`;
`04-calculus.tex:34–77,141–158,223–241,291–313,356–402`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.RetestCompatibility.DerivativePassive Hilbert16.CleanRoom.Series
open ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b}
  {P Z : FrameAtom C} {D : PacketData P.core}

def OperandMap.matching (f : OperandMap P Z) (listed : ListsChildDomains Z.core) : OperandMap P Z :=
  { f with toDemandClosure := matchingClosure Z.core listed }

def DerivativeRule.scheduledOperand {slot : ComplexDerivativeSlot (n + k)}
    (dependent : DependentListItemsRead P.core D) : OperandMap P (retainedStepAtom P D slot) :=
  (retainedOperandMap (slot := slot) dependent).matching
    (derivativeListsChildDomains (retainedKept ((Nat.zero_le _).trans_lt P.core.firstBand.isLt) P.core D slot))

end Hilbert16.CleanRoom.JointGrowth
