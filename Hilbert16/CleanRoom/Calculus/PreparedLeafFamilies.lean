import Hilbert16.CleanRoom.Calculus.PositiveJointPoint
import Hilbert16.CleanRoom.Calculus.TerminalTrackedAdvance
import Hilbert16.CleanRoom.Calculus.PositiveFreeJoint
import Hilbert16.CleanRoom.Calculus.TerminalTrackedCompose
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.TerminalRootClock
import Hilbert16.CleanRoom.Calculus.TerminalTrackedLeaf
/-! # Leaf readings at a prepared answer

A finite set of read and free leaves determines one compact room. Once
the starting answer is fixed inside it, the terminal distances are
chosen before the selected family and the pointwise angle caps.
Source: `03-separation.tex:91–112,142–172,1065–1166,1211–1299,1335–1427`;
`04-calculus.tex:494–605`.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The earlier-child condition and final exponent of every read or free
leaf used by the boundedness, limit and free-derivative arguments. -/
theorem readOrFreeLeaf_zero {hm : 0 < m} (Dc : DerivativeChain C hm)
    (freeZero : FreeZeroSubtrees Dc) (L : ℕ) {a : ℝ} (ha : 0 < a)
    (below : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ L →
      ∀ (sign : Bool) (node : Fin m) (c : ℝ), c ∈ (Dc.packet w).tree.children sign node 0 → 0 < c → a < c)
    {As : Set ℝ} {x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ}
    (used : x ∈ ReadLeaves Dc L {((0 : Space m), (0 : ℝ))} As ∪ FreeLeaves Dc L a) :
    x.1.length ≤ L ∧ x.2.1 (lastBand hm) = x.2.2 ∧
    ∀ (p : Fin m) (c : ℝ), c < x.2.1 p → ZeroSubtree (Dc.packet x.1).tree
      (PacketLabel.child p (prefixCoefficients x.2.1 p) c) := by
  rcases used with h | ⟨len, l, earliest, coords⟩
  · obtain ⟨last, first⟩ := readLeaves_good (fun y hy => by
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨rfl, Or.inl rfl⟩) h
    exact ⟨h.1, last, earlierZero_of_firstNegative (Dc.positive x.1) first⟩
  · refine ⟨len, ?_, ?_⟩
    · rw [coords]
      exact freeLeafAt_last hm (F.freeNode l) a
    · rw [coords]
      exact earlierZero_of_free (Dc.positive x.1) (freeZero x.1 l earliest) ha
        (fun sign c hc pos => below x.1 len sign _ c hc pos)

end Hilbert16.CleanRoom.JointGrowth
