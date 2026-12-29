import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveFreeJoint
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveLimitJoint
/-! # The part inside the contours on the joint route

The order of the choices: the asked words give the bound `L` of the word lengths; the growth exponent `G` is fixed by
`L` (`GrowthFixedByWords`); the free exponent `a` below every positive child of the zero prefixes is fixed by the
packets of the words (`exists_free_exponent`); the prefixed leaves are read at the exponents `(L' + 1) G`,
`a + (L' + 1) G` and `(L' + 1) G + 1` for the bounds `L' ≤ L`; one closed ball about the germ serves the terminal
families at all these leaves and the free leaves (`exists_jointLeaves_ball`); the joint transport into that ball gives
an open neighbourhood of the germ and thresholds (named premise `JointThrough`, from the datum certified through
points), and the room is that neighbourhood. The terminal families at the leaves are those at one distance `Lc` fixed
with `L` (`CappedTerminalWords`), and the joint transport at the width `Lc` asks the lead `Dfix + 2 max Lc 0`, so the
one lead is fixed with the asked words. Then the bounds, the limits and the free decay inside the contours hold
for every marked configuration (`insideBoundSequences_of_fixedPremises`, `insideLimitSequences_of_fixedPremises`,
`insideFreeSequences_of_fixedPremises`).
Source: `03-separation.tex:91–112,149–156,1094–1166,1211–1427`; `04-calculus.tex:494–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The representatives fixed by the words (named premise): for every bound `L` on the word lengths a finite list `E` of
requests, an order and an open neighbourhood of the germ, such that every configuration whose words are within `L`, whose
working request asks the demands of the members of `E`, has at least that order and its larger room in the
neighbourhood, has the representatives read by the decay at every common far threshold at whose forward targets the
response covers its demands. -/
def RepsFixedByWords (D : PacketData C) (continuation : RoomComplexPathSupply C D) {hm : 0 < m}
    (Dc : DerivativeChain C hm) : Prop :=
  ∀ L : ℕ, ∃ (E : List (PacketRequest m n k b)) (J : ℕ) (U : Set (ComplexSpace n)),
    IsOpen U ∧ complexify b ∈ U ∧
    ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) (c : CoreConfiguration D continuation room words)
      (far : RateThreshold m), wordBound c.request' ≤ L → c.Demands E → J ≤ (D.plan c.Q).working.jetOrder →
      J ≤ (D.plan c.Q).working.taylorOrder → (D.plan c.Q).working.ordinary.larger ⊆ U → CommonFar c.A far →
      (∀ i z, ForwardTarget c.A far i z →
        (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z) →
      BandRepReads c Dc far

/-- The read leaves grow with the set of exponents. -/
theorem readLeaves_mono {hm : 0 < m} {Dc : DerivativeChain C hm} {L : ℕ} {special : Set (Space m × ℝ)}
    {As Bs : Set ℝ} (h : As ⊆ Bs) : ReadLeaves Dc L special As ⊆ ReadLeaves Dc L special Bs := by
  rintro x ⟨hl, hs | ⟨sign, b', r, α, a, ha, rest⟩⟩
  · exact ⟨hl, Or.inl hs⟩
  · exact ⟨hl, Or.inr ⟨sign, b', r, α, a, h ha, rest⟩⟩

/-- The words of a configuration are within the total length of the asked words. -/
theorem CoreConfiguration.wordBound_le_asked {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {room : Set (ComplexSpace n)} {words : PacketRequest m n k b} (c : CoreConfiguration D continuation room words)
    {asked : Finset (List (ComplexDerivativeSlot (n + k)))} (inside : words.derivatives ⊆ asked) :
    wordBound c.request' ≤ asked.sum List.length := by
  unfold wordBound
  rw [c.before.derivatives]
  exact Finset.sum_le_sum_of_subset_of_nonneg inside fun _ _ _ => Nat.zero_le _

end Hilbert16.CleanRoom
