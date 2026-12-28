import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.MatchingPrefixCuts
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsListItems
import Hilbert16.CleanRoom.Calculus.ScheduledCloseChildren
import Hilbert16.CleanRoom.Calculus.ScheduledMatchingClosure
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The retained derivative at matching cuts

The derivative is evaluated with the same preparation, growth
price and cutoff jets. For the closure of its own demands we take
only the uses of the actual truncations.
Source: `03-separation.tex:91–112,132–147,191–205,1146–1162`;
`04-calculus.tex:34–77,141–158,223–241,291–313,356–402`. -/

set_option autoImplicit false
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

theorem DerivativeRule.scheduledOperand_next {slot : ComplexDerivativeSlot (n + k)}
    (dependent : DependentListItemsRead P.core D) (Q : PacketRequest m n k b) :
    (scheduledOperand (slot := slot) dependent).next Q = closeChildren (retainedStepAtom P D slot).core Q :=
  rfl

theorem DerivativeRule.scheduledOperand_held {slot : ComplexDerivativeSlot (n + k)}
    (dependent : DependentListItemsRead P.core D) (closed : (scheduledOperand (slot := slot) dependent).Closed R)
    (held : HeldDemandsKept R Q) :
    HeldDemandsKept R ((scheduledOperand (slot := slot) dependent).next Q) :=
  heldDemandsKept_closeChildren (C := (retainedStepAtom P D slot).core) closed held

#print axioms DerivativeRule.scheduledOperand
#print axioms DerivativeRule.scheduledOperand_held

end Hilbert16.CleanRoom.JointGrowth
