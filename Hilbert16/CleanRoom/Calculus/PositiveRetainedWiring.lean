import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.DerivativeRebaseRooms
import Hilbert16.CleanRoom.Calculus.JointThroughWords
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveJointFixed
import Hilbert16.CleanRoom.Calculus.PositiveJointWiring
import Hilbert16.CleanRoom.Calculus.PositiveNegativeLast
import Hilbert16.CleanRoom.Calculus.PositiveNegativeRate
import Hilbert16.CleanRoom.Calculus.PositiveWordRepresentatives
import Hilbert16.CleanRoom.Calculus.PositiveZeroCoefficients
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The angular replies along the chain of the words

On a positive packet the chain of the words is the chain of the retained derivative packets (`retainedChain`). Its data
keep the rebase with nested rooms of the datum (`rebaseRoomsOf_retainedWordPacket`), its zero children at the free nodes
have zero subtrees (`retainedChain_freeZeroSubtrees`), and the datum certified through points gives the joint transport
of its words into balls (`jointThrough_of_certifiedThrough`); the zero coefficients of its words are the jets of the
words of the zero coefficient on a ball about the germ (`retainedChain_zeroCoefficientJetsOn`), and its representatives
are fixed by the words, through the label requests of the words asked by the working request
(`retainedChain_repsFixedByWords`). So the part inside the contours needs, of the chain, only the growth exponents fixed
by the words; with the decay of the deleted children at the bands before the last (at the last band they vanish) this
gives the angular replies of the text.
Source: `03-separation.tex:78–156,1211–1427`; `04-calculus.tex:34–90,245–313,356–402,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The part inside the contours at a mark function along the chain of the words, from the growth exponents fixed by
the words at the bands after the first. -/
theorem insideCoreMark_of_retained (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (capped : ∀ positive (L : ℕ), ∃ Lc : ℝ, CappedTerminalWords (retainedChain hm C D positive) L Lc)
    (growth : ∀ positive, GrowthFixedAfterFirst D continuation (retainedChain hm C D positive)) :
    InsideCoreMark D continuation mark :=
  insideCoreMark_of_joint hm (retainedChain hm C D) capped
    (retainedChain_freeZeroSubtrees hm C D) (fun positive => GrowthFixedByWords.of_afterFirst (growth positive))
    (fun positive => JointGrowth.retainedChain_repsFixedByWords hm C D continuation positive)
    (fun through positive => jointThrough_of_certifiedThrough hm C D continuation positive through)
    (retainedChain_zeroCoefficientJetsOn hm C D)

/-- The angular replies of the text along the chain of the words, from the decay of the deleted children at the bands
before the last and the growth exponents of the chain fixed by the words at the bands after the first. -/
theorem positiveAngularReplies_of_retained (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (forwardKeeps : ForwardContinuation D continuation) (negative : NegativeDecayBelowLast D continuation)
    (capped : ∀ positive (L : ℕ), ∃ Lc : ℝ, CappedTerminalWords (retainedChain hm C D positive) L Lc)
    (growth : ∀ positive, GrowthFixedAfterFirst D continuation (retainedChain hm C D positive)) :
    PositiveAngularReplies D continuation mark :=
  positiveAngularReplies_of_partsMark forwardKeeps (negativeCoreAsked_of_belowLast negative)
    (insideCoreMark_of_retained hm C D continuation capped growth)

/-- The angular replies of the text along the chain of the words, from the rate of the deleted children at the bands
before the last fixed before the configurations (`NegativeRateBelowLast`, the order of the source: the rate from the
zero subtree before the family, the factor per family) and the growth exponents of the chain fixed by the words at the
bands after the first. -/
theorem positiveAngularReplies_of_retainedRate (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (forwardKeeps : ForwardContinuation D continuation) (negative : NegativeRateBelowLast D continuation)
    (capped : ∀ positive (L : ℕ), ∃ Lc : ℝ, CappedTerminalWords (retainedChain hm C D positive) L Lc)
    (growth : ∀ positive, GrowthFixedAfterFirst D continuation (retainedChain hm C D positive)) :
    PositiveAngularReplies D continuation mark :=
  positiveAngularReplies_of_partsMark forwardKeeps (negativeCoreAsked_of_rate negative)
    (insideCoreMark_of_retained hm C D continuation capped growth)

/-- With one band the angular replies of the text hold along the chain of the words: no deleted child lies before the
last band and no symbol jet is read after the first. -/
theorem positiveAngularReplies_of_retained_one (hm : 0 < m) (one : m = 1) (C : PacketCore Tag F n b) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (forwardKeeps : ForwardContinuation D continuation)
    (capped : ∀ positive (L : ℕ), ∃ Lc : ℝ, CappedTerminalWords (retainedChain hm C D positive) L Lc) :
    PositiveAngularReplies D continuation mark :=
  positiveAngularReplies_of_retained hm C D continuation forwardKeeps (negativeDecayBelowLast_of_one one) capped
    (fun _ => growthFixedAfterFirst_of_one one)

#print axioms insideCoreMark_of_retained
#print axioms positiveAngularReplies_of_retained
#print axioms positiveAngularReplies_of_retained_one
#print axioms positiveAngularReplies_of_retainedRate

end Hilbert16.CleanRoom
