import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveDecay
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveReadAssembly
import Hilbert16.CleanRoom.Calculus.PositiveReadFreeCases
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # Growth exponents fixed by the words

The growth of the symbol jets read by the decay at a band has one exponent fixed by a bound on the lengths of the words,
before the room: the growth constant of the finitely many labels of the words is a datum of the request, uniform over the
families (`03-separation.tex:149–156`). The constants may depend on the family and the sequence. With the exponent fixed,
the exponents of the leaves read are fixed by the words, and so are the leaves and a compact terminal room for them.
Source: `03-separation.tex:149–156`; `04-calculus.tex:494–605`. -/

set_option autoImplicit false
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

/-- Growth with a fixed exponent is growth. -/
theorem BandFiberGrowthWith.growthAt {c : CoreConfiguration D continuation room words} {Dc : DerivativeChain C hm}
    {G : ℝ} {sign : Bool} {b r : Fin m} {i : ℕ → c.ι} {z : ℕ → ℂ} (h : BandFiberGrowthWith c Dc G sign b r i z) :
    BandFiberGrowthAt c Dc sign b r i z :=
  fun w slot l hw hl α hα hn hr p u hu => by
    obtain ⟨M, hM⟩ := h w slot l hw hl α hα hn hr p u hu
    exact ⟨G, M, hM⟩

/-- No symbol jet is read at the first band: the mixed bands of its labels are the bands before it. -/
theorem bandFiberGrowthWith_first (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm) (G : ℝ)
    (sign : Bool) {b r : Fin m} (hb : b.val = 0) (i : ℕ → c.ι) (z : ℕ → ℂ) : BandFiberGrowthWith c Dc G sign b r i z := by
  intro w slot l _ hl
  have h := (List.mem_filter.mp hl).2
  simp only [decide_eq_true_eq, Fin.coe_castSucc] at h
  omega

/-- Growth exponents fixed by the words at the bands after the first (named premise): `GrowthFixedByWords` for the bands
`b` with `0 < b`; the first band reads no symbol jet. -/
def GrowthFixedAfterFirst (D : PacketData C) (continuation : RoomComplexPathSupply C D) (Dc : DerivativeChain C hm) :
    Prop :=
  ∀ L : ℕ, ∃ G : ℝ, 0 ≤ G ∧
    ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) (c : CoreConfiguration D continuation room words)
      (far : RateThreshold m), wordBound c.request' ≤ L → c.Grown →
    ∀ (sign : Bool) (b : Fin m), 0 < b.val → ∀ (i : ℕ → c.ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign b ∧
        ForwardTarget c.A far (i q) (z q)) →
      (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
      BandFiberGrowthWith c Dc G sign b b i z

/-- The growth exponents at the bands after the first are the growth exponents fixed by the words. -/
theorem GrowthFixedByWords.of_afterFirst {Dc : DerivativeChain C hm} (h : GrowthFixedAfterFirst D continuation Dc) :
    GrowthFixedByWords D continuation Dc := by
  intro L
  obtain ⟨G, hG, serve⟩ := h L
  refine ⟨G, hG, fun room words c far hL grown sign b i z pts levels => ?_⟩
  rcases Nat.eq_zero_or_pos b.val with hb | hb
  · exact bandFiberGrowthWith_first c Dc G sign hb i z
  · exact serve room words c far hL grown sign b hb i z pts levels

/-- With one band there is no band after the first. -/
theorem growthFixedAfterFirst_of_one {Dc : DerivativeChain C hm} (one : m = 1) :
    GrowthFixedAfterFirst D continuation Dc := by
  intro L
  refine ⟨0, le_rfl, fun room words c far hL grown sign b hb => ?_⟩
  exfalso
  have := b.isLt
  omega

#print axioms BandFiberGrowthWith
#print axioms GrowthFixedByWords
#print axioms BandFiberGrowthWith.growthAt
#print axioms bandFiberGrowthWith_first
#print axioms GrowthFixedAfterFirst
#print axioms GrowthFixedByWords.of_afterFirst
#print axioms growthFixedAfterFirst_of_one

end Hilbert16.CleanRoom
