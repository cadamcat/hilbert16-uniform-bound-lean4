import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Rules
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalCapReferences
/-! # Real logarithm bounds between consecutive free nodes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.InversePackets.DatumEstimates

private theorem freeLog_as_real {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (l : Fin k) {u : ℝ} (after : P.start < u) :
    P.freeLog u l = (P.referenceLog (F.freeNode l) u : ℂ) := by
  apply Complex.ext
  · exact (P.free_agreement l u after).symm
  · simpa only [Complex.ofReal_im] using P.freeLog_real u after l

/-- Consecutive free nodes have logarithms that differ by at most one
constant times the real exponential clock, including when the gap is
capped. Source: 02-flags.tex:288–336,429–487. -/
theorem consecutive_free_log_upper {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (rules : FollowsFreeRules P) (i j : Fin k)
    (adjacent : (F.freeNode j).val = (F.freeNode i).val + 1) :
    ∃ C : ℝ, ∀ u : ℝ, P.start < u →
      P.referenceLog (F.freeNode i) u ≤ P.referenceLog (F.freeNode j) u + C * Real.exp u := by
  obtain ⟨A, q, B, tuning, allRules⟩ := rules
  have rule := allRules i
  rcases allRules i with ⟨last, _⟩ | ⟨next, nextIndex, options⟩ |
    ⟨length, chain, terminal, pos, first, _, links, _⟩
  · have := (F.freeNode j).isLt
    omega
  · have same : next = j := F.freeNode.injective (Fin.ext (nextIndex.trans adjacent.symm))
    subst next
    rcases options with ⟨_, _, _, formula⟩ | ⟨d, child, owner, _⟩
    · let g := Real.log (A.scale q (F.freeNode i)) - Real.log (A.scale q (F.freeNode j))
      refine ⟨g / Real.exp P.anchor, ?_⟩
      intro u after
      have h := formula (u : ℂ)
      rw [freeLog_as_real P i after, freeLog_as_real P j after] at h
      have equal : P.referenceLog (F.freeNode i) u =
          P.referenceLog (F.freeNode j) u + g * Real.exp (u - P.anchor) := by
        apply Complex.ofReal_injective
        push_cast
        exact h
      rw [equal, Real.exp_sub]
      apply le_of_eq
      ring
    · let x := capInput (gapAt A q (F.freeNode i) (F.freeNode j))
        (tuning i * A.scale q (F.freeNode child))
      refine ⟨x / Real.exp P.anchor, ?_⟩
      intro u after
      have estimates := globalFreeNodeRule_capped_reference_estimates A q P B tuning i j child
        adjacent d owner rule u after
      have h := estimates.2.2.2.1
      change P.referenceLog (F.freeNode i) u - P.referenceLog (F.freeNode j) u ≤
        expGap x P.anchor u at h
      rw [expGap, Real.exp_sub] at h
      calc
        _ ≤ P.referenceLog (F.freeNode j) u + x * (Real.exp u / Real.exp P.anchor) := by linarith
        _ = _ := by ring
  · let zeroIndex : Fin length := ⟨0, pos⟩
    have start : chain zeroIndex.castSucc = F.freeNode j := Fin.ext (first.trans adjacent.symm)
    exact ((links zeroIndex).1 ⟨j, start.symm⟩).elim

#print axioms consecutive_free_log_upper

end Hilbert16.LocalElimination
