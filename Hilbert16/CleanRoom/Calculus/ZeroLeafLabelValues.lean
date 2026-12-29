import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.CleanedLastBand
import Hilbert16.CleanRoom.Calculus.SelectedPlacementAlong
import Hilbert16.CleanRoom.Calculus.CertifiedValueAt
import Hilbert16.CleanRoom.Calculus.CleanedTransitionOn
/-! # The values of the packet at the read labels from the label leaves

The premise of the induction along the sequences of one family (`ChainDecayAlongFamily`) asks, beside the
representatives and the growth of the symbol jets, the decay of the raw values at the read first-negative labels of the
packets of all words up to the bound. For the empty word the packet is the packet itself, and there the values follow
from the leaf of the family at each such label (`LabelValueDecayInnerPastPower`, from a leaf chain at an exponent
through the label, `ZeroLeafLabel`): along a sequence past the levels `q`, the points are past the level of the leaf
eventually, and the evaluation jet at a point of the domain of the label is the germ jet at the lift and input. So the
premise reduces to the representatives, the values of the packets of the nonempty words and the growth
(`ChainOtherPartsAlongFamily`, named premise) and the label leaves at the finitely many read labels.
A first-negative label `α` at the level `p + 1` is the earlier child `α p` of the prefix at band `p` of a first-negative
exponent (`exists_exponent_of_firstNegative_label`), which is where `ZeroLeafLabel` applies.
Source: `04-calculus.tex:494–537`, the induction on the derivative order `04-calculus.tex:513–526`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
open scoped Topology

section Levels

variable {m k : ℕ} {F : FlagSignature m k}

end Levels

/-- **A first-negative label is an earlier child of a first-negative exponent.** For a first-negative label `α` at the
level `p + 1` there is an exponent whose coordinates are first-negative, have the prefix of `α` before `p`, and exceed
`α p` at `p`: the label's coordinates before `p`, then `α p / 2` when `α p < 0` and `α p + 1` otherwise, then zeros. -/
theorem exists_exponent_of_firstNegative_label {m : ℕ} {p : Fin m} {α : Space (p.val + 1)}
    (hα : Hilbert16.CleanRoom.FirstNegative α) :
    ∃ ν : Retest.FlagExponent m,
      (∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0) ∧
      prefixCoefficients (exponentCoordinates m ν) p = Fin.init α ∧
      α (Fin.last p.val) < exponentCoordinates m ν p := by
  classical
  obtain ⟨r, hr0, hrneg⟩ := hα
  set a : ℝ := α (Fin.last p.val) with ha
  set xp : ℝ := if a < 0 then a / 2 else a + 1 with hxp
  have hxa : a < xp := by
    rw [hxp]
    split_ifs with h
    · linarith
    · linarith
  let x : Space m := fun i =>
    if h : i.val < p.val then α ⟨i.val, Nat.lt_succ_of_lt h⟩ else if i = p then xp else 0
  have hxlt : ∀ (i : Fin m) (h : i.val < p.val), x i = α ⟨i.val, Nat.lt_succ_of_lt h⟩ := fun i h => by
    simp only [x, dif_pos h]
  have hxp' : x p = xp := by
    simp [x]
  refine ⟨exponentOfCoordinates m x, ?_, ?_, ?_⟩
  · rw [exponentCoordinates_ofCoordinates]
    by_cases hrl : r.val < p.val
    · refine ⟨⟨r.val, by omega⟩, fun i hi => ?_, ?_⟩
      · have hi' : i.val < r.val := hi
        rw [hxlt i (by omega)]
        exact hr0 ⟨i.val, by omega⟩ hi'
      · rw [hxlt ⟨r.val, by omega⟩ hrl]
        exact hrneg
    · have hrv : r.val = p.val := by omega
      have hrlast : r = Fin.last p.val := Fin.ext hrv
      have haneg : a < 0 := by
        rw [ha, ← hrlast]
        exact hrneg
      refine ⟨p, fun i hi => ?_, ?_⟩
      · have hi' : i.val < p.val := hi
        rw [hxlt i hi']
        have hir : i.val < r.val := by omega
        exact hr0 ⟨i.val, by omega⟩ hir
      · rw [hxp', hxp, if_pos haneg]
        linarith
  · rw [exponentCoordinates_ofCoordinates]
    funext i
    show x ⟨i.val, lt_trans i.isLt p.isLt⟩ = α (Fin.castSucc i)
    rw [hxlt _ i.isLt]
    rfl
  · rw [exponentCoordinates_ofCoordinates, hxp']
    exact hxa

/-- The child of the prefix of a label at its last coordinate is the label. -/
theorem child_init_last {m : ℕ} (p : Fin m) (α : Space (p.val + 1)) :
    PacketLabel.child p (Fin.init α) (α (Fin.last p.val)) = ⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, α⟩ := by
  unfold PacketLabel.child
  rw [Fin.snoc_init_self]

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type}

namespace DerivativeChain

end DerivativeChain

end Hilbert16.CleanRoom.Cleanup
