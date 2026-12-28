import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedSource
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveFreeJoint
import Hilbert16.CleanRoom.Calculus.PositiveJointCases
import Hilbert16.CleanRoom.Calculus.PositiveJointPoint
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveLeafTerminal
import Hilbert16.CleanRoom.Calculus.PositiveZeroEarlierRooms
import Hilbert16.CleanRoom.Calculus.PreparedTerminalLeaf
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.TerminalTrackedLeaf
import Hilbert16.CleanRoom.Calculus.TerminalTrackedRead
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.FirstLeafItemRoom
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.SuccessorFamilies
/-! # Leaf readings at a prepared answer

A finite set of read and free leaves determines one compact room. Once
the starting answer is fixed inside it, the terminal distances are
chosen before the selected family and the pointwise angle caps.
Source: `03-separation.tex:91–112,142–172,1065–1166,1211–1299,1335–1427`;
`04-calculus.tex:494–605`.
-/

set_option autoImplicit false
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

/-- The terminal family can be placed at the marked points of any
admitted family of the prepared starting answer. -/
theorem PreparedTerminalSuccessors.placedLeaf
    (ell : Space m) (zero : ∀ (p : Fin m) (c : ℝ), c < ell p →
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∃ r : ℝ, 0 < r ∧ ∀ (P : PreparedTerminalSuccessors D) (a : P.Answer), (P.request a).retainedJoins = ∅ →
      (P.request a).ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
      ∃ L : ℝ, 0 ≤ L ∧
      ∀ (S : ControlledHistoryFamily D (P.request a)), P.admits a S →
        ClockValuesAtMost S.family.threshold 0 →
        (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) →
      ∀ (sign : Bool) (j : Fin m) (z : ℕ → ℂ) (low : Fin m → ℝ), (∀ l, 0 < low l) →
        (∀ᶠ q in atTop, (S.family.test q).workingAnchor + L ≤ (z q).re) →
        ∃ (N : ℕ) (T : ControlledTerminalFamily D.pathSupply (packetLastBand C) ell
            (ell (packetLastBand C)) (packetLastBand_last C)),
          (∀ l : Fin m, (l = j ∨ l.val + 1 = j.val) → 2 * T.epsilon l ≤ low l) ∧ T.backstep ≤ L ∧
          ∀ q, T.anchor q = (z (q + N)).re ∧
            LeafAt (T.isolated q) (S.family.test (q + N)) (S.evaluation (q + N)).lift sign j (z (q + N)) := by
  let ν := exponentOfCoordinates m ell
  have coordinates : exponentCoordinates m ν = ell := exponentCoordinates_ofCoordinates _ _
  have earlier (p : Fin m) (c : ℝ) (hc : c < exponentCoordinates m ν p) :
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c) := by
    rw [coordinates] at hc ⊢
    exact zero p c hc
  obtain ⟨r, hr, room, items⟩ := exists_zero_earlier_rooms C ν (earlier (packetLastBand C))
  refine ⟨r, hr, fun P a joins inside => ?_⟩
  let K := Metric.closedBall (fun j => (b j : ℂ)) r
  obtain ⟨L, nonneg, read⟩ := P.leaf ν earlier a joins K (isCompact_closedBall _ _) inside room items
  refine ⟨L, nonneg, fun S admitted clock anchored sign j z low low0 past => ?_⟩
  have picked := read S anchored clock admitted (fun l => low l / 2) (fun l => half_pos (low0 l))
    (fun q => (z q).re) past
  rw [coordinates] at picked
  exact picked.leafAt sign j z low

#print axioms readOrFreeLeaf_zero
#print axioms PreparedTerminalSuccessors.placedLeaf

end Hilbert16.CleanRoom.JointGrowth
