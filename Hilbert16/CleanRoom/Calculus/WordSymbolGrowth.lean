import Hilbert16.CleanRoom.Calculus.WordSymbolDemands
/-! # The symbols of the words evaluated on a family of the packet, with their growth

A family of the packet whose request contains the preparation along a word of a request `r` of the packet of the word, and
whose labels of that preparation grow, carries an evaluation of the packet of the word on the same tests, with the same lifts,
whose labels of `r` grow: each letter is one kept derivative, evaluated on the overlay of its request and transported in growth
(`exists_wordEvaluation`). The growth constant along the word reads only the shape of `r` (`wordGrowth_sameShape`).

At the end of the word the symbol of a band is evaluated, and the tail labels of its tail request grow
(`exists_wordSymbolTailGrowth`). On a response whose labels asked by its working request grow at the growth bound of the datum
with a threshold of rates and gaps (the growth clause of the continuation), with the working request containing the items of the
member of `E` and its orders and rooms, the constant is fixed by the member: the growth bound of the datum at the member, carried
along the word, and the symbol's growth constant at the fixed tail request (`exists_wordSymbolTailGrowth_of_asked`).
Source: `03-separation.tex:93–103,149–156`; `04-calculus.tex:95–127,245–313,356–402,494–537`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

variable (hm : 0 < m)

/-- The growth constant of a request of the packet of a word, from a growth constant of its preparation along the word. -/
def wordGrowth (C : PacketCore Tag F n b) (D : PacketData C) :
    List (ComplexDerivativeSlot (n + k)) → PacketRequest m n k b → ℝ → ℝ
  | [], _, K => K
  | slot :: w, r, K => (wordKept hm C D w slot).evaluationMap.growthTransport r
      (wordGrowth C D w ((wordKept hm C D w slot).evaluationMap.prepare r) K)

/-- The growth constant along a word reads only the shape of the request. -/
theorem wordGrowth_sameShape (C : PacketCore Tag F n b) (D : PacketData C) :
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (r r' : PacketRequest m n k b), r.SameGrowthShape r' → ∀ K : ℝ,
      wordGrowth hm C D w r K = wordGrowth hm C D w r' K
  | [], _, _, _, _ => rfl
  | slot :: w, r, r', h, K => by
    have inv := (wordKept hm C D w slot).evaluationMap.growthControlInvariant r r' h
    change (wordKept hm C D w slot).evaluationMap.growthTransport r
        (wordGrowth hm C D w ((wordKept hm C D w slot).evaluationMap.prepare r) K) =
      (wordKept hm C D w slot).evaluationMap.growthTransport r'
        (wordGrowth hm C D w ((wordKept hm C D w slot).evaluationMap.prepare r') K)
    rw [wordGrowth_sameShape C D w _ _ inv.2 K]
    exact inv.1 _

end Hilbert16.CleanRoom.JointGrowth
