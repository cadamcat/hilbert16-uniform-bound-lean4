import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.CleanRoom.Calculus.PositiveJointCases
import Hilbert16.CleanRoom.Calculus.PositiveLeafTerminal
import Hilbert16.CleanRoom.Calculus.PositiveReadFixed
import Hilbert16.CleanRoom.Calculus.PositiveJointSource
/-! # The joint source of the bounds at leaves fixed by the words

The read leaves of the words up to a length, with the zero leaves and the prefixed leaves of finitely many exponents, are
finitely many. In a chain of positive packets whose data have capped terminal families at one distance (named premise
`CappedTerminalWords`), one small closed ball about the germ serves all of them: the terminal families along certified
families exist at every read leaf
for every joinless request whose larger box lies in the ball (`terminalAlongCertifiedAt_of_firstNegative` at each leaf,
the least radius). With the joint transport into that ball, the joint source of the bounds at one exponent follows, and
with the representatives, the growth at the exponent `G` fixed by the words and the gaps, the bounds inside the contours.
Source: `03-separation.tex:91–112,149–156,1094–1166,1211–1427`; `04-calculus.tex:494–571`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m} {Lf Lc : ℝ}

/-- The read leaves of finitely many special leaves and exponents are finitely many. -/
theorem finite_readLeaves (Dc : DerivativeChain C hm) (L : ℕ) {special : Set (Space m × ℝ)} {As : Set ℝ}
    (hs : special.Finite) (hA : As.Finite) : (ReadLeaves Dc L special As).Finite := by
  have key : ∀ w : List (ComplexDerivativeSlot (n + k)), {y : Space m × ℝ | y ∈ special ∨
      ∃ (sign : Bool) (b' r : Fin m) (α : Space b'.val) (a : ℝ), a ∈ As ∧
        reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp b'.castSucc.isLt) α ∧ FirstNegative α ∧
        Dc.ReadLabel L α ∧ y = readLeaf hm b' α r a}.Finite := by
    intro w
    refine hs.union ?_
    have sub : {y : Space m × ℝ | ∃ (sign : Bool) (b' r : Fin m) (α : Space b'.val) (a : ℝ), a ∈ As ∧
        reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp b'.castSucc.isLt) α ∧ FirstNegative α ∧
        Dc.ReadLabel L α ∧ y = readLeaf hm b' α r a} ⊆
        ⋃ (sign : Bool) (b' : Fin m) (r : Fin m), ⋃ a ∈ As, (fun α => readLeaf hm b' α r a) ''
          {α : Space b'.val | reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp b'.castSucc.isLt) α ∧
            Dc.ReadLabel L α} := by
      rintro y ⟨sign, b', r, α, a, ha, hr, -, hn, rfl⟩
      simp only [Set.mem_iUnion]
      exact ⟨sign, b', r, a, ha, α, ⟨hr, hn⟩, rfl⟩
    refine Set.Finite.subset ?_ sub
    exact Set.finite_iUnion fun sign => Set.finite_iUnion fun b' => Set.finite_iUnion fun r =>
      hA.biUnion fun a _ => (Dc.finite_readLabel_reachable L (Dc.packet w).tree sign
        (Nat.lt_succ_iff.mp b'.castSucc.isLt)).image _
  have hW := List.finite_length_le (ComplexDerivativeSlot (n + k)) L
  refine (hW.biUnion fun w _ => (key w).image (fun y => (w, y))).subset ?_
  rintro ⟨w, y⟩ ⟨hw, hy⟩
  exact Set.mem_biUnion hw ⟨y, hy, rfl⟩

end Hilbert16.CleanRoom
