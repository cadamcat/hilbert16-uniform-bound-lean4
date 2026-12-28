import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKept
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveFreeJoint
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.SymbolChildren
import Hilbert16.CleanRoom.Calculus.ZeroSubtreeWords
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The derivative chain of the words

The packets of the words, each the kept derivative of the packet before it with the retained owning symbols of that packet,
form a derivative chain: the packet of the empty word is the packet, every packet has full data and is positive, the
derivative steps restrict the packet and so keep its band logarithms, the raw of the packet of `slot :: w` is the derivative
raw of the packet of `w` with the retained symbols, its tree keeps the children of the tree before it, and the children of a
retained symbol at its own band under the zero prefix are nonnegative. After the earliest free input of a word the packet
of the word has the zero subtree under the zero prefix through the node of that input.
Source: `04-calculus.tex:315–402,494–537,588–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The packets of the words keep the band logarithms of the packet: every derivative step restricts the packet. -/
theorem retainedWordPacket_logarithm (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C) :
    ∀ w : List (ComplexDerivativeSlot (n + k)), (JointGrowth.retainedWordPacket hm C D w).1.logarithm = C.logarithm
  | [] => rfl
  | slot :: w => ((JointGrowth.retainedKept hm (JointGrowth.retainedWordPacket hm C D w).1
      (JointGrowth.retainedWordPacket hm C D w).2 slot).restriction.logarithm).trans
        (retainedWordPacket_logarithm hm C D w)

/-- The derivative chain of the words of a positive packet with data: the packets of the words with their data and the
retained owning symbols of the packet of each word. Source: `04-calculus.tex:315–402,494–537`. -/
def retainedChain (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C) (positive : C.tree.array.IsPositive) :
    DerivativeChain C hm where
  packet w := (JointGrowth.retainedWordPacket hm C D w).1
  empty := rfl
  data w := (JointGrowth.retainedWordPacket hm C D w).2
  positive := JointGrowth.retainedWordPacket_positive hm C D positive
  logarithm := retainedWordPacket_logarithm hm C D
  symbols w slot q := (RetestCompatibility.DerivativePassive.retainedSymbols (JointGrowth.retainedWordPacket hm C D w).1
    (JointGrowth.retainedWordPacket hm C D w).2 q slot).atlas
  raw_step w slot sign α := JointGrowth.retainedKept_raw hm _ _ slot sign α
  children_step w slot sign i π c hc := by
    change c ∈ (JointGrowth.retainedKept hm (JointGrowth.retainedWordPacket hm C D w).1
      (JointGrowth.retainedWordPacket hm C D w).2 slot).core.tree.children sign i π
    rw [JointGrowth.retainedKept_children hm _ _ slot]
    exact Set.mem_union_left _ hc
  symbol_nonneg w slot q sign c hc :=
    RetestCompatibility.DerivativePassive.retainedSymbols_children_nonneg _ _ q slot sign hc

/-- In the chain of the words, the packet of a word whose earliest free input is `l` has the zero subtree under the zero
prefix through the node of `l`. Source: `04-calculus.tex:315–402,588–605`. -/
theorem retainedChain_zeroSubtree (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C)
    (positive : C.tree.array.IsPositive) (w : List (ComplexDerivativeSlot (n + k))) (l : Fin k)
    (earliest : EarliestFreeDerivative (F := F) w l) :
    ZeroSubtree ((retainedChain hm C D positive).packet w).tree (PacketLabel.child (F.freeNode l) 0 0) :=
  JointGrowth.retainedWordPacket_zeroSubtree hm C D positive w l earliest

/-- The chain of the words pays the zero subtrees after the earliest free input which the free decay reads.
Source: `04-calculus.tex:588–592`. -/
theorem retainedChain_freeZeroSubtrees (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C)
    (positive : C.tree.array.IsPositive) : FreeZeroSubtrees (retainedChain hm C D positive) :=
  fun w l earliest => retainedChain_zeroSubtree hm C D positive w l earliest

#print axioms retainedWordPacket_logarithm
#print axioms retainedChain
#print axioms retainedChain_zeroSubtree
#print axioms retainedChain_freeZeroSubtrees

end Hilbert16.CleanRoom
