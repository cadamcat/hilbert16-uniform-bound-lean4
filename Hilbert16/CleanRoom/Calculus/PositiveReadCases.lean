import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveDecay
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveGapTransfer
import Hilbert16.CleanRoom.Calculus.PositiveGrowthExponent
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveReadSequence
import Hilbert16.CleanRoom.Calculus.PositiveReadValues
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # The bound of the word jets along points of the fringe of the band before, in two cases

Along target points of band `j` of the response which lie in its fringe of the band `b = j - 1`, the growth exponents
of the symbol jets read at both bands are fixed first. Then the joint source gives a subsequence and one of two cases
for all leaves at once: in case A the placed leaves read band `j`; in case B they read band `b`, and the gap of the
response carries the bound of the word jets of the zero-prefix raw of `b` to that of `j`
(`CoreConfiguration.exists_subseq_bounded_of_cases`). Source: `03-separation.tex:1128–1209,1335–1354`;
`04-calculus.tex:95–109,494–537,561–575`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours Hilbert16.OwningSymbols
  Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m}

/-- Representatives of the derivative raws at a band along a sequence (the clause read by the decay). -/
def BandRepresentatives (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm) (sign : Bool)
    (b : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ) : Prop :=
  ∀ w slot (α : Space b.val), w.length < wordBound c.request' → (α = 0 ∨ FirstNegative α) →
    Dc.ReadLabel (wordBound c.request') α → reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp b.castSucc.isLt) α →
    ∀ᶠ q in atTop, Nonempty (RepresentativeAt ((Dc.packet (slot :: w)).raw sign ⟨b.castSucc, α⟩)
      ((c.O.evaluation (i q)).lift sign b) ((c.O.family.test (i q)).input (z q)))

/-- Exponential growth of the symbol jets read by the decay at a band along a sequence. -/
def BandFiberGrowth (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm) (sign : Bool)
    (b : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ) : Prop :=
  ∀ w slot (l : Fin m), w.length < wordBound c.request' → l ∈ mixedBands hm b.castSucc →
    ∀ α : Space b.val, (α = 0 ∨ FirstNegative α) → Dc.ReadLabel (wordBound c.request') α →
    reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp b.castSucc.isLt) α →
    ∀ p : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 l)
      (prefixFamily (Dc.symbols w slot l) l 0) sign b.castSucc α,
    ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ wordBound c.request' →
      ExpGrowth (fun q => germJet ((Dc.symbols w slot l).raw sign ⟨b.castSucc, p.val.2⟩)
        ((c.O.evaluation (i q)).lift sign b) ((c.O.family.test (i q)).input (z q)) u)
        (fun q => (((c.O.family.test (i q)).geometry.determination sign b).scale b (z q)).re)

/-- Along usable target points of band `j` in the fringe of the band `b = j - 1`, with small errors of the members
eventually, representatives and growth at both bands, the gap of the response, and a joint source which for every pair
of exponents gives a subsequence with the placed leaves of one of the two bands, the word jets of the zero-prefix raw of
`j` are eventually bounded along a subsequence. -/
theorem CoreConfiguration.exists_subseq_bounded_of_cases (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O)
    {word : List (ComplexDerivativeSlot (n + k))} (hmem : word ∈ c.request'.derivatives) {sign : Bool}
    {bnd j : Fin m} (hj : bnd.val + 1 = j.val) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (usable : ∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign j)
    (fringe : ∀ q, z q ∈ ((c.O.family.test (i q)).geometry.room sign bnd).fringe)
    (target : ∀ q, ForwardTarget c.A far (i q) (z q))
    (targets : ∀ far' : RateThreshold m, CommonFar c.A far' →
      ∀ᶠ q in atTop, ForwardTarget c.A far' (i q) (z q))
    (errO : ∀ᶠ q in atTop, (c.O.family.test (i q)).geometry.error.value (z q).re ≤ 1 / 10)
    (repsJ : BandRepresentatives c Dc sign j i z) (growthJ : BandFiberGrowth c Dc sign j i z)
    (repsB : BandRepresentatives c Dc sign bnd i z) (growthB : BandFiberGrowth c Dc sign bnd i z)
    (source : ∀ A A' : ℝ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((ZeroLeafPlaced c Dc word sign j (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') A sign j j (fun q => i (ψ q)) (fun q => z (ψ q))) ∨
      (ZeroLeafPlaced c Dc word sign bnd (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') A' sign bnd bnd (fun q => i (ψ q)) (fun q => z (ψ q))))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ M : ℝ, ∀ᶠ q in atTop,
      ‖((c.O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ M := by
  have hword := length_le_wordBound hmem
  have usableB : ∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign bnd := fun q =>
    ⟨(fringe q).1, (fringe q).2.2⟩
  have hZ : ∀ {b' : Fin m}, (∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign b') →
      ∀ᶠ q in atTop, 0 ≤ (((c.O.family.test (i q)).geometry.determination sign b').scale b' (z q)).re :=
    fun hu => Filter.Eventually.of_forall fun q =>
      ((c.O.family.test (i q)).geometry.scale_re_positive le_rfl (hu q).1).le
  obtain ⟨G, hG, hGall⟩ := Dc.exists_growth_exponent (wordBound c.request') sign j.castSucc
    (fun q => (c.O.evaluation (i q)).lift sign j) (fun q => (c.O.family.test (i q)).input (z q)) _ (hZ usable)
    growthJ
  obtain ⟨G', hG', hGall'⟩ := Dc.exists_growth_exponent (wordBound c.request') sign bnd.castSucc
    (fun q => (c.O.evaluation (i q)).lift sign bnd) (fun q => (c.O.family.test (i q)).input (z q)) _ (hZ usableB)
    growthB
  obtain ⟨ψ, hψ, cases⟩ := source (((wordBound c.request' : ℝ) + 1) * G) (((wordBound c.request' : ℝ) + 1) * G')
  refine ⟨ψ, hψ, ?_⟩
  rcases cases with ⟨zero, leaves⟩ | ⟨zero, leaves⟩
  · exact c.bounded_along_of_placed Dc branches cover hword i z repsJ hG hGall hψ (fun q => usable (ψ q))
      (fun q => target (ψ q)) (hψ.tendsto_atTop.eventually errO) zero leaves
  · have hB := c.bounded_along_of_placed Dc branches cover hword i z repsB hG' hGall' hψ (fun q => usableB (ψ q))
      (fun q => target (ψ q)) (hψ.tendsto_atTop.eventually errO) zero leaves
    exact bounded_next_of_gap gaps hmem hj (fun q => i (ψ q)) (fun q => z (ψ q))
      (Filter.Eventually.of_forall fun q => fringe (ψ q))
      (fun far' common => hψ.tendsto_atTop.eventually (targets far' common)) hB

#print axioms CoreConfiguration.exists_subseq_bounded_of_cases

end Hilbert16.CleanRoom
