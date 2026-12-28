import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.JointThroughWords
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveJointFixed
import Hilbert16.CleanRoom.Calculus.PositiveJointWiring
import Hilbert16.CleanRoom.Calculus.PositiveNegativeLast
import Hilbert16.CleanRoom.Calculus.PositiveNegativeRate
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveRetainedWiring
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PositiveWordRepresentatives
import Hilbert16.CleanRoom.Calculus.PositiveZeroCoefficients
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Angular replies on one controlled family with bounded forward jets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The selected reply on one family with bounded forward jets and small jets on fixed windows
about its original anchors. The estimates are read at their stated lead.
Source: `04-calculus.tex:46–77,197–205,494–605`. -/
abbrev PositiveAngularRepliesBounded (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  PositiveAngularRepliesAfterAtUsing .bounded (CertifiedBoundedThrough D mark) (ZeroPrefixPruned C) D continuation mark

/-- The inside estimates are obtained from the bounded certified word families.
The old and bounded strip controls use the same terminal leaf placements. -/
theorem insideCoreMark_of_boundedRetained (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (capped : ∀ positive (L : ℕ), ∃ Lc : ℝ, CappedTerminalWordsUsing .bounded (retainedChain hm C D positive) L Lc)
    (growth : ∀ positive, GrowthFixedAfterFirst D continuation (retainedChain hm C D positive)) :
    InsideCoreMarkUsing .bounded D continuation mark :=
  insideCoreMark_of_jointUsing hm (retainedChain hm C D) capped
    (retainedChain_freeZeroSubtrees hm C D) (fun positive => GrowthFixedByWords.of_afterFirst (growth positive))
    (fun positive => JointGrowth.retainedChain_repsFixedByWords hm C D continuation positive)
    (fun through positive => jointThrough_of_certifiedBoundedThrough hm C D continuation positive through)
    (retainedChain_zeroCoefficientJetsOn hm C D)

/-- The angular estimates and cleaned transitions on the selected response, along the chain of the words.
Source: `03-separation.tex:91–147,1168–1209,1211–1427`; `04-calculus.tex:46–77,245–313,494–605`. -/
theorem positiveAngularRepliesBounded_of_retainedRate (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (forward : ForwardContinuation D continuation) (negative : NegativeRateBelowLast D continuation)
    (capped : ∀ positive (L : ℕ), ∃ Lc : ℝ, CappedTerminalWordsUsing .bounded (retainedChain hm C D positive) L Lc)
    (growth : ∀ positive, GrowthFixedAfterFirst D continuation (retainedChain hm C D positive)) :
    PositiveAngularRepliesBounded D continuation mark :=
  positiveAngularReplies_of_boundedPartsMark forward (negativeCoreAsked_of_rate negative)
    (insideCoreMark_of_boundedRetained hm C D continuation capped growth)

/-- For one band the first band is also last, so there are no deleted children before the last
and no symbol estimates after the first. -/
theorem positiveAngularRepliesBounded_of_one (one : m = 1) (C : PacketCore Tag F n b) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (forward : ForwardContinuation D continuation)
    (capped : ∀ positive (L : ℕ), ∃ Lc : ℝ,
      CappedTerminalWordsUsing .bounded (retainedChain (by omega : 0 < m) C D positive) L Lc) :
    PositiveAngularRepliesBounded D continuation mark :=
  positiveAngularReplies_of_boundedPartsMark forward (negativeCoreAsked_of_belowLast (negativeDecayBelowLast_of_one one))
    (insideCoreMark_of_boundedRetained (by omega) C D continuation capped (fun _ => growthFixedAfterFirst_of_one one))

#print axioms insideCoreMark_of_boundedRetained
#print axioms positiveAngularRepliesBounded_of_retainedRate
#print axioms positiveAngularRepliesBounded_of_one

end Hilbert16.CleanRoom
