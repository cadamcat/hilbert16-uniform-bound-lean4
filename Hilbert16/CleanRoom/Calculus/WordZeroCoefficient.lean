import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.OrdinaryProducers.DifferentiatedCoefficient
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The zero coefficient of the packets of the words

The tree of a derivative core is the differentiated series of the packet's tree; at exponent zero the differentiated series of
a positive packet is the slot derivative of the zero coefficient, since the source support is nonnegative and the owning
symbols have triangular support (`differentiatedArraySeries_coeff_zero`). The packets of the words are positive, so the zero
coefficient of the packet of a word is the zero coefficient of the packet differentiated along the word.
Source: `04-calculus.tex:356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The zero coefficient of a derivative core of a positive packet is the slot derivative of the packet's zero coefficient.
Source: `04-calculus.tex:387–400`. -/
theorem derivativeConstruction_zero_coefficient {C : PacketCore Tag F n b} (hC : C.tree.array.IsPositive)
    {S : OwningDerivativeSymbols C} {slot : ComplexDerivativeSlot (n + k)} (K : DerivativeConstruction C S slot)
    (sign : Bool) :
    (K.core.tree.array sign).coeff 0 = coefficientSlotDerivative slot ((C.tree.array sign).coeff 0) := by
  have hseries := Hilbert16.OrdinaryProducers.differentiatedArraySeries_coeff_zero S slot sign
    (C.tree.array sign) (fun ν hν => hC sign ν hν)
  have hformal := congrArg
    (fun s : HahnSeries (Retest.FlagExponent m) (ComplexOrdinaryGerm b) => s.coeff 0) (K.formal sign)
  exact hformal.trans hseries

/-- A germ differentiated along a word: the last slot of the word first, as the packets of the words are built. -/
def wordSlotDerivative (w : List (ComplexDerivativeSlot (n + k))) (c : ComplexOrdinaryGerm b) : ComplexOrdinaryGerm b :=
  w.foldr coefficientSlotDerivative c

variable (hm : 0 < m)

/-- The zero coefficient of the packet of a word of a positive packet is the packet's zero coefficient differentiated along the
word. Source: `04-calculus.tex:356–402`. -/
theorem retainedWordPacket_zero_coefficient (C : PacketCore Tag F n b) (D : PacketData C)
    (positive : C.tree.array.IsPositive) (sign : Bool) :
    ∀ w : List (ComplexDerivativeSlot (n + k)),
      ((retainedWordPacket hm C D w).1.tree.array sign).coeff 0 =
        wordSlotDerivative w ((C.tree.array sign).coeff 0)
  | [] => rfl
  | slot :: w => by
    have step := derivativeConstruction_zero_coefficient (retainedWordPacket_positive hm C D positive w)
      (retainedKept hm (retainedWordPacket hm C D w).1 (retainedWordPacket hm C D w).2 slot) sign
    change ((retainedKept hm (retainedWordPacket hm C D w).1 (retainedWordPacket hm C D w).2 slot).core.tree.array sign).coeff 0 =
      coefficientSlotDerivative slot (wordSlotDerivative w ((C.tree.array sign).coeff 0))
    rw [step, retainedWordPacket_zero_coefficient C D positive sign w]

#print axioms derivativeConstruction_zero_coefficient
#print axioms retainedWordPacket_zero_coefficient

end Hilbert16.CleanRoom.JointGrowth
