import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Pending.GlobalFreeRuleRestriction
import Hilbert16.ChartRoomContinuation.InitialAdjacentFreeGap
import Hilbert16.ChartRoomContinuation.InitialExceptionalBoundedGap
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Rules
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalCapReferences
/-! # Logarithmic gaps at predecessors without an uncapped datum -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.InversePackets.DatumEstimates

/-- A dependent predecessor is bounded by the triangular row. A free
predecessor with no uncapped datum is capped, and a bound on the actual
tunings controls the logarithm of its gap. The cap child need only be
later than the predecessor.
Source: `02-flags.tex:298–336,338–364,809–814`. -/
theorem initialPath_noDatum_logGap_of_tuning_bound
    {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    {A : FlagSequence F} {q : ℕ} {B : ℝ} {tuning : Fin k → ℝ}
    (rules : ∀ l, GlobalFreeNodeRule A q P B tuning l)
    {M K : ℝ} (backgroundCap : 0 ≤ M) (tunings : ∀ l, tuning l ≤ K)
    {i j : Fin m} (adjacent : j.val = i.val + 1) {u : ℝ} (past : P.start < u)
    (one : 1 ≤ P.referenceLog j u)
    (ordered : ∀ a b, a ≤ b → P.referenceLog b u ≤ P.referenceLog a u)
    (background : |P.referenceBackground u i| ≤ M)
    (noDatum : P.uncappedAnchor i = none) :
    Real.log (1 + (P.referenceLog i u - P.referenceLog j u)) ≤
      (1 + Real.log (1 + max (coeffMass (F.coefficient i) + M) K)) * P.referenceLog j u := by
  let R := max (coeffMass (F.coefficient i) + M) K
  have iBefore : i < j := by rw [Fin.lt_def, adjacent]; exact Nat.lt_succ_self _
  have gapNonnegative : 0 ≤ P.referenceLog i u - P.referenceLog j u :=
    sub_nonneg.mpr (ordered i j iBefore.le)
  by_cases free : i ∈ Set.range F.freeNode
  · obtain ⟨l, rfl⟩ := free
    have rule := (rules l).on_domain A q P B tuning l
    rcases rule with ⟨last, _⟩ | ⟨next, nextIndex, cases⟩ | ⟨len, chain, terminal, lenPositive,
        first, last, links, inputPositive, datum, _⟩
    · have bounded := j.isLt
      omega
    · have nextEq : F.freeNode next = j := Fin.ext (nextIndex.trans adjacent.symm)
      rcases cases with ⟨_, _, datum, _⟩ | ⟨d, child, owner, _⟩
      · rw [noDatum] at datum
        contradiction
      · let x := capInput (gapAt A q (F.freeNode l) (F.freeNode next)) (tuning l * A.scale q (F.freeNode child))
        have data := rule_capped ((rules l).on_domain A q P B tuning l) nextIndex owner
        have gap := (globalFreeNodeRule_capped_reference_estimates A q P B tuning l next child
          nextIndex d owner (rules l) u past).1
        have after : j ≤ F.freeNode child := by
          rw [Fin.le_def, adjacent]
          exact Nat.succ_le_of_lt (Fin.lt_def.mp owner.2.2.1)
        have g : P.referenceLog (F.freeNode l) u - P.referenceLog j u =
            capFun x P.anchor (tuning l) (P.referenceLog (F.freeNode child)) u := by
          simpa only [x, nextEq] using gap
        rw [g]
        exact initialCapped_logGap_le (show 0 < x from data.input_pos)
          data.tuning_pos ((tunings l).trans (show K ≤ R from le_max_right _ _)) (ordered j _ after) one
    · rw [noDatum] at datum
      contradiction
  · have bound := initialDependent_logGap_le P adjacent free backgroundCap past one gapNonnegative
      (ordered j) background
    have comparison : coeffMass (F.coefficient i) + M ≤ R := le_max_left _ _
    have positive : 0 < 1 + (coeffMass (F.coefficient i) + M) := by
      have := coeffMass_nonneg (F.coefficient i)
      linarith
    have logComparison : Real.log (1 + (coeffMass (F.coefficient i) + M)) ≤ Real.log (1 + R) :=
      Real.log_le_log positive (add_le_add le_rfl comparison)
    exact bound.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl logComparison) (zero_le_one.trans one))

#print axioms initialPath_noDatum_logGap_of_tuning_bound

end Hilbert16.FramePolynomial.ChartRoomAssembly
