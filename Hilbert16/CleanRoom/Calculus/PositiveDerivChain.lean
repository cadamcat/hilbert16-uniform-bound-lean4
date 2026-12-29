import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Mathlib
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
/-! # The zero-prefix raws of the derivative packets along a word, up to fast decay

A chain of kept derivatives of a packet along words: the packet of `slot :: w` is the kept derivative of the packet of
`w` at `slot`, owned at the first band, with symbol atlases whose children at their own band under the zero prefix are
nonnegative, and its tree keeps the children of the previous one. Along a sequence of lifted points at which the
derivative raws at zero and negative labels of one band have representatives, when the raw values at the reachable negative labels decay fast and the symbol jets grow at most
exponentially, the jets of the raws at the reachable negative labels decay fast along every word (induction on the
length: one derivative step moves the last slot of the word to the next packet, and its mixed part has shorter jets at
negative labels), and the zero-prefix raw of the packet of a word differs from the jet of the word of the zero-prefix
raw of the packet by a fast decaying sequence. This is the asymptotic form of the identity of the zero-prefix functions
of the cleanup lemma: the deleted terms are those at negative prefixes. Source: `04-calculus.tex:356–402,494–537`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A chain of kept derivatives of a packet along words, owned at the first band, with full packet data, positive,
with the band logarithms of the packet: the raw of the packet of `slot :: w` is the derivative raw of the packet of `w`
with symbol atlases whose children at their own band under the zero prefix are nonnegative (later exponents of the
symbols may be negative), and its tree keeps the children of the previous one. -/
structure DerivativeChain (C : PacketCore Tag F n b) (hm : 0 < m) where
  packet : List (ComplexDerivativeSlot (n + k)) → PacketCore Tag F n b
  empty : packet [] = C
  data : ∀ w, PacketData (packet w)
  positive : ∀ w, (packet w).tree.array.IsPositive
  logarithm : ∀ w, (packet w).logarithm = C.logarithm
  symbols : List (ComplexDerivativeSlot (n + k)) → ComplexDerivativeSlot (n + k) → Fin m → PacketAtlas Tag F n b
  raw_step : ∀ w slot sign α, (packet (slot :: w)).raw sign α =
    derivRaw (packet w).toPacketAtlas (symbols w slot) ⟨0, hm⟩ 0 slot sign α
  children_step : ∀ w slot sign (i : Fin m) (π : Space i.val) (c : ℝ),
    c ∈ (packet w).tree.children sign i π → c ∈ (packet (slot :: w)).tree.children sign i π
  symbol_nonneg : ∀ w slot (q : Fin m) sign (c : ℝ), c ∈ (symbols w slot q).tree.children sign q 0 → 0 ≤ c

/-- Reachability passes to a tree with more children. -/
theorem reachableRawPrefix_mono {T U : PacketTree m n b} {sign : Bool} {d : ℕ} {hd : d ≤ m} {α : Space d}
    (h : reachableRawPrefix T sign hd α)
    (sub : ∀ (i : Fin m) (π : Space i.val) (c : ℝ), c ∈ T.children sign i π → c ∈ U.children sign i π) :
    reachableRawPrefix U sign hd α :=
  fun i => sub _ _ _ (h i)

namespace DerivativeChain

variable {C : PacketCore Tag F n b} {hm : 0 < m}

/-- With the zero prefix of a level reachable in the packet, it is reachable at that level in every packet of the chain,
whose trees keep the children. -/
theorem zero_reach_of_reach (Dc : DerivativeChain C hm) {sign : Bool} {e : Fin (m + 1)}
    (reach : reachableRawPrefix C.tree sign (Nat.lt_succ_iff.mp e.isLt) (0 : Space e.val)) :
    ∀ w : List (ComplexDerivativeSlot (n + k)),
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) (0 : Space e.val) := by
  intro w
  induction w with
  | nil =>
    rw [Dc.empty]
    exact reach
  | cons slot w ih =>
    exact reachableRawPrefix_mono ih fun i π c hc => Dc.children_step w slot sign i π c hc

end DerivativeChain

end Hilbert16.CleanRoom
