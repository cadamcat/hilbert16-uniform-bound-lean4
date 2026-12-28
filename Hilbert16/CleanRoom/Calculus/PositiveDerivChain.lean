import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveDecay
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.PacketCalculus.RawPrefixFibers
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

set_option autoImplicit false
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

/-- With the zero branch at every zero prefix of the packet, the zero prefixes are reachable in every packet of the
chain, whose trees keep the children. -/
theorem zero_reach_of_branches (Dc : DerivativeChain C hm) (branches : ZeroPrefixBranches C) :
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (sign : Bool) (e : Fin (m + 1)),
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) (0 : Space e.val) := by
  intro w sign e
  induction w with
  | nil =>
    rw [Dc.empty]
    intro i
    exact branches sign _
  | cons slot w ih =>
    exact reachableRawPrefix_mono ih fun i π c hc => Dc.children_step w slot sign i π c hc

#print axioms zero_reach_of_branches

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

#print axioms zero_reach_of_reach

/-- Along a sequence of lifted points at which the derivative raws at the zero and negative labels of a band have
representatives, with fast decaying raw values at the reachable negative labels and exponentially growing symbol jets,
for the packets of the words of length at most `L`, the jets of the raws at the reachable negative labels decay fast
along every word whose length added to that of the packet's word is at most `L`. Source: `04-calculus.tex:504–534`. -/
theorem fastDecay_negative (Dc : DerivativeChain C hm) (L : ℕ) (sign : Bool) (e : Fin (m + 1)) (t : ℕ → Tag)
    (x : ℕ → ComplexSpace (n + k)) (Z : ℕ → ℝ)
    (reps : ∀ w slot (α : Space e.val), w.length < L → (α = 0 ∨ FirstNegative α) →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
      ∀ᶠ q in atTop, Nonempty (RepresentativeAt ((Dc.packet (slot :: w)).raw sign ⟨e, α⟩) (t q) (x q)))
    (values : ∀ w (α : Space e.val), w.length ≤ L →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
      FirstNegative α → FastDecay (fun q => germJet ((Dc.packet w).raw sign ⟨e, α⟩) (t q) (x q) []) Z)
    (growth : ∀ w slot (q : Fin m) (γ : Space e.val), w.length < L →
      reachableRawPrefix (Dc.symbols w slot q).tree sign (Nat.lt_succ_iff.mp e.isLt) γ →
      ∀ u : List (ComplexDerivativeSlot (n + k)),
        ExpGrowth (fun i => germJet ((Dc.symbols w slot q).raw sign ⟨e, γ⟩) (t i) (x i) u) Z) :
    ∀ (v w : List (ComplexDerivativeSlot (n + k))) (α : Space e.val), v.length + w.length ≤ L →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α → FirstNegative α →
      FastDecay (fun q => germJet ((Dc.packet w).raw sign ⟨e, α⟩) (t q) (x q) v) Z := by
  suffices main : ∀ (M : ℕ) (v : List (ComplexDerivativeSlot (n + k))), v.length ≤ M →
      ∀ w (α : Space e.val), v.length + w.length ≤ L →
        reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
        FirstNegative α → FastDecay (fun q => germJet ((Dc.packet w).raw sign ⟨e, α⟩) (t q) (x q) v) Z from
    fun v => main v.length v le_rfl
  intro M
  induction M with
  | zero =>
    intro v hv w α hvw hreach hneg
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hv)]
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hv), List.length_nil, Nat.zero_add] at hvw
    exact values w α hvw hreach hneg
  | succ M ih =>
    intro v hv w α hvw hreach hneg
    rcases List.eq_nil_or_concat v with rfl | ⟨v', slot, rfl⟩
    · rw [List.length_nil, Nat.zero_add] at hvw
      exact values w α hvw hreach hneg
    rw [List.concat_eq_append] at hv hvw ⊢
    rw [List.length_append, List.length_singleton] at hv hvw
    have hv' : v'.length ≤ M := by omega
    have next := ih v' hv' (slot :: w) α (by rw [List.length_cons]; omega)
      (reachableRawPrefix_mono hreach fun i π c hc => Dc.children_step w slot sign i π c hc) hneg
    have repsD : ∀ᶠ q in atTop, Nonempty (RepresentativeAt
        (derivRaw (Dc.packet w).toPacketAtlas (Dc.symbols w slot) ⟨0, hm⟩ 0 slot sign ⟨e, α⟩) (t q) (x q)) :=
      (reps w slot α (by omega) (Or.inr hneg) hreach).mono fun q h => by rw [← Dc.raw_step]; exact h
    have mixed := fastDecay_mixedJet (Dc.packet w).toPacketAtlas (Dc.symbols w slot) hm slot sign e α t x Z v'
      repsD (Or.inr hneg) (fun q => Dc.symbol_nonneg w slot q sign)
      (fun β hβ hβn u hu => ih u (hu.trans hv') w β (by omega) hβ hβn)
      (fun q γ hγ => growth w slot q γ (by omega) hγ)
    refine (next.sub mixed).congr ?_
    filter_upwards [repsD] with q ⟨r⟩
    rw [germJet_slot_eq (Dc.packet w).toPacketAtlas (Dc.symbols w slot) hm slot sign e α r hreach v', Dc.raw_step]

#print axioms fastDecay_negative

/-- Under the same premises, with the zero prefixes reachable in every packet of the chain, the zero-prefix raw of the
packet of `u ++ w` along `v` differs from that of the packet of `w` along `v ++ u` by a fast decaying sequence, when
the three lengths add up to at most `L`. Source: `04-calculus.tex:356–402,494–537`. -/
theorem fastDecay_zero_shift (Dc : DerivativeChain C hm) (L : ℕ) (sign : Bool) (e : Fin (m + 1)) (t : ℕ → Tag)
    (x : ℕ → ComplexSpace (n + k)) (Z : ℕ → ℝ)
    (reps : ∀ w slot (α : Space e.val), w.length < L → (α = 0 ∨ FirstNegative α) →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
      ∀ᶠ q in atTop, Nonempty (RepresentativeAt ((Dc.packet (slot :: w)).raw sign ⟨e, α⟩) (t q) (x q)))
    (values : ∀ w (α : Space e.val), w.length ≤ L →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
      FirstNegative α → FastDecay (fun q => germJet ((Dc.packet w).raw sign ⟨e, α⟩) (t q) (x q) []) Z)
    (growth : ∀ w slot (q : Fin m) (γ : Space e.val), w.length < L →
      reachableRawPrefix (Dc.symbols w slot q).tree sign (Nat.lt_succ_iff.mp e.isLt) γ →
      ∀ u : List (ComplexDerivativeSlot (n + k)),
        ExpGrowth (fun i => germJet ((Dc.symbols w slot q).raw sign ⟨e, γ⟩) (t i) (x i) u) Z)
    (zeroReach : ∀ w, reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) (0 : Space e.val)) :
    ∀ (u w v : List (ComplexDerivativeSlot (n + k))), u.length + w.length + v.length ≤ L →
      FastDecay (fun q => germJet ((Dc.packet (u ++ w)).raw sign ⟨e, 0⟩) (t q) (x q) v -
        germJet ((Dc.packet w).raw sign ⟨e, 0⟩) (t q) (x q) (v ++ u)) Z := by
  have negative := Dc.fastDecay_negative L sign e t x Z reps values growth
  intro u
  induction u with
  | nil =>
    intro w v _
    exact (FastDecay.zero).congr (Eventually.of_forall fun q => by simp)
  | cons s u ih =>
    intro w v huv
    rw [List.length_cons] at huv
    have hlen : (u ++ w).length = u.length + w.length := List.length_append
    have repsD : ∀ᶠ q in atTop, Nonempty (RepresentativeAt
        (derivRaw (Dc.packet (u ++ w)).toPacketAtlas (Dc.symbols (u ++ w) s) ⟨0, hm⟩ 0 s sign ⟨e, 0⟩) (t q) (x q)) :=
      (reps (u ++ w) s 0 (by omega) (Or.inl rfl) (zeroReach _)).mono fun q h => by rw [← Dc.raw_step]; exact h
    have mixed := fastDecay_mixedJet (Dc.packet (u ++ w)).toPacketAtlas (Dc.symbols (u ++ w) s) hm s sign e 0 t x Z v
      repsD (Or.inl rfl) (fun q => Dc.symbol_nonneg (u ++ w) s q sign)
      (fun β hβ hβn u' hu' => negative u' (u ++ w) β (by omega) hβ hβn)
      (fun q γ hγ => growth (u ++ w) s q γ (by omega) hγ)
    have hv : (v ++ [s]).length = v.length + 1 := by rw [List.length_append, List.length_singleton]
    refine (mixed.add (ih w (v ++ [s]) (by omega))).congr ?_
    filter_upwards [repsD] with q ⟨r⟩
    have step := germJet_slot_eq (Dc.packet (u ++ w)).toPacketAtlas (Dc.symbols (u ++ w) s) hm s sign e 0 r
      (zeroReach _) v
    rw [← Dc.raw_step] at step
    have hassoc : v ++ [s] ++ u = v ++ s :: u := by simp
    change germJet ((Dc.packet (s :: (u ++ w))).raw sign ⟨e, 0⟩) (t q) (x q) v -
        germJet ((Dc.packet w).raw sign ⟨e, 0⟩) (t q) (x q) (v ++ s :: u) = _
    rw [← hassoc, step]
    ring

#print axioms fastDecay_zero_shift

/-- The zero-prefix raw of the packet of a word of length at most `L`, along the empty word, differs from the jet of
the word of the zero-prefix raw of the packet by a fast decaying sequence. Source: `04-calculus.tex:494–537`. -/
theorem fastDecay_word (Dc : DerivativeChain C hm) (L : ℕ) (sign : Bool) (e : Fin (m + 1)) (t : ℕ → Tag)
    (x : ℕ → ComplexSpace (n + k)) (Z : ℕ → ℝ)
    (reps : ∀ w slot (α : Space e.val), w.length < L → (α = 0 ∨ FirstNegative α) →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
      ∀ᶠ q in atTop, Nonempty (RepresentativeAt ((Dc.packet (slot :: w)).raw sign ⟨e, α⟩) (t q) (x q)))
    (values : ∀ w (α : Space e.val), w.length ≤ L →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
      FirstNegative α → FastDecay (fun q => germJet ((Dc.packet w).raw sign ⟨e, α⟩) (t q) (x q) []) Z)
    (growth : ∀ w slot (q : Fin m) (γ : Space e.val), w.length < L →
      reachableRawPrefix (Dc.symbols w slot q).tree sign (Nat.lt_succ_iff.mp e.isLt) γ →
      ∀ u : List (ComplexDerivativeSlot (n + k)),
        ExpGrowth (fun i => germJet ((Dc.symbols w slot q).raw sign ⟨e, γ⟩) (t i) (x i) u) Z)
    (zeroReach : ∀ w, reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) (0 : Space e.val))
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word.length ≤ L) :
    FastDecay (fun q => germJet ((Dc.packet word).raw sign ⟨e, 0⟩) (t q) (x q) [] -
      germJet (C.raw sign ⟨e, 0⟩) (t q) (x q) word) Z := by
  have h := Dc.fastDecay_zero_shift L sign e t x Z reps values growth zeroReach word [] []
    (by simpa using hword)
  simp only [List.append_nil, List.nil_append] at h
  rw [Dc.empty] at h
  exact h

#print axioms fastDecay_word

/-- The premises of the decay along a sequence of lifted points at the labels of one band, for the packets of the
words of length at most `L`: representatives of the derivative raws at the reachable zero and negative labels, fast
decay of the raw values at the reachable negative labels and exponential growth of the symbol jets. -/
def DecayAlong (Dc : DerivativeChain C hm) (L : ℕ) (sign : Bool) (e : Fin (m + 1)) (t : ℕ → Tag)
    (x : ℕ → ComplexSpace (n + k)) (Z : ℕ → ℝ) : Prop :=
  (∀ w slot (α : Space e.val), w.length < L → (α = 0 ∨ FirstNegative α) →
    reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
    ∀ᶠ q in atTop, Nonempty (RepresentativeAt ((Dc.packet (slot :: w)).raw sign ⟨e, α⟩) (t q) (x q))) ∧
  (∀ w (α : Space e.val), w.length ≤ L → reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
    FirstNegative α → FastDecay (fun q => germJet ((Dc.packet w).raw sign ⟨e, α⟩) (t q) (x q) []) Z) ∧
  (∀ w slot (q : Fin m) (γ : Space e.val), w.length < L →
    reachableRawPrefix (Dc.symbols w slot q).tree sign (Nat.lt_succ_iff.mp e.isLt) γ →
    ∀ u : List (ComplexDerivativeSlot (n + k)),
      ExpGrowth (fun i => germJet ((Dc.symbols w slot q).raw sign ⟨e, γ⟩) (t i) (x i) u) Z)

/-- The asymptotic identity of the zero-prefix raws along a word of length at most `L` from the premises of the
decay. -/
theorem fastDecay_word_of (Dc : DerivativeChain C hm) {L : ℕ} {sign : Bool} {e : Fin (m + 1)} {t : ℕ → Tag}
    {x : ℕ → ComplexSpace (n + k)} {Z : ℕ → ℝ}
    (reach : reachableRawPrefix C.tree sign (Nat.lt_succ_iff.mp e.isLt) (0 : Space e.val))
    (h : Dc.DecayAlong L sign e t x Z)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word.length ≤ L) :
    FastDecay (fun q => germJet ((Dc.packet word).raw sign ⟨e, 0⟩) (t q) (x q) [] -
      germJet (C.raw sign ⟨e, 0⟩) (t q) (x q) word) Z :=
  Dc.fastDecay_word L sign e t x Z h.1 h.2.1 h.2.2 (Dc.zero_reach_of_reach reach) word hword

#print axioms fastDecay_word_of

end DerivativeChain

/-- The zero branch at every zero prefix makes the zero prefix of every level reachable. -/
theorem zeroReach_of_branches {C : PacketCore Tag F n b} (branches : ZeroPrefixBranches C) (sign : Bool)
    (e : Fin (m + 1)) : reachableRawPrefix C.tree sign (Nat.lt_succ_iff.mp e.isLt) (0 : Space e.val) :=
  fun _ => branches sign _

#print axioms zeroReach_of_branches

end Hilbert16.CleanRoom
