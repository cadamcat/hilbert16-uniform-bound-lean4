import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveReadAssembly
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
/-! # Growth exponents fixed by the words

The growth of the symbol jets read by the decay at a band has one exponent fixed by a bound on the lengths of the words,
before the room: the growth constant of the finitely many labels of the words is a datum of the request, uniform over the
families (`03-separation.tex:149–156`). The constants may depend on the family and the sequence. With the exponent fixed,
the exponents of the leaves read are fixed by the words, and so are the leaves and a compact terminal room for them.
Source: `03-separation.tex:149–156`; `04-calculus.tex:494–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours Hilbert16.OwningSymbols
  Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m}

/-- The growth of the symbol jets read by the decay at a band `b` along a sequence, at the scale of a band `r`, with the
exponent `G` (`BandFiberGrowthAt` with `ExpGrowthAt G` in place of `ExpGrowth`). -/
def BandFiberGrowthWith (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm) (G : ℝ)
    (sign : Bool) (b r : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ) : Prop :=
  ∀ w slot (l : Fin m), w.length < wordBound c.request' → l ∈ mixedBands hm b.castSucc →
    ∀ α : Space b.val, (α = 0 ∨ FirstNegative α) → Dc.ReadLabel (wordBound c.request') α →
    reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp b.castSucc.isLt) α →
    ∀ p : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 l)
      (prefixFamily (Dc.symbols w slot l) l 0) sign b.castSucc α,
    ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ wordBound c.request' →
      ExpGrowthAt G (fun q => germJet ((Dc.symbols w slot l).raw sign ⟨b.castSucc, p.val.2⟩)
        ((c.O.evaluation (i q)).lift sign b) ((c.O.family.test (i q)).input (z q)) u)
        (fun q => (((c.O.family.test (i q)).geometry.determination sign b).scale r (z q)).re)

/-- Growth exponents fixed by the words (named premise): for every bound `L` on the lengths of the words one exponent
`G ≥ 0`, such that for every room, words and grown configuration whose words are within the bound, along every sequence of
usable target points of one side and band ready at the levels `q`, the symbol jets read at the band have exponential
growth with exponent `G` at the scale of the band itself. -/
def GrowthFixedByWords (D : PacketData C) (continuation : RoomComplexPathSupply C D) (Dc : DerivativeChain C hm) :
    Prop :=
  ∀ L : ℕ, ∃ G : ℝ, 0 ≤ G ∧
    ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) (c : CoreConfiguration D continuation room words)
      (far : RateThreshold m), wordBound c.request' ≤ L → c.Grown →
    ∀ (sign : Bool) (b : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign b ∧
        ForwardTarget c.A far (i q) (z q)) →
      (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
      BandFiberGrowthWith c Dc G sign b b i z

end Hilbert16.CleanRoom
