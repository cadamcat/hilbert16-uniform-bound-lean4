import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveReadSequence
import Hilbert16.CleanRoom.Calculus.PositiveGapTransfer
/-! # The bound of the word jets along points of the fringe of the band before, in two cases

Along target points of band `j` of the response which lie in its fringe of the band `b = j - 1`, the growth exponents
of the symbol jets read at both bands are fixed first. Then the joint source gives a subsequence and one of two cases
for all leaves at once: in case A the placed leaves read band `j`; in case B they read band `b`, and the gap of the
response carries the bound of the word jets of the zero-prefix raw of `b` to that of `j`
(`CoreConfiguration.exists_subseq_bounded_of_cases`). Source: `03-separation.tex:1128–1209,1335–1354`;
`04-calculus.tex:95–109,494–537,561–575`. -/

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

end Hilbert16.CleanRoom
