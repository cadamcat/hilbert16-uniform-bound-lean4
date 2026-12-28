import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Pending.GlobalFreeRuleRestriction
import Hilbert16.ChartRoomContinuation.InitialExceptionalLogGap
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Rules
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalCapReferences
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalUncappedReferences
/-! # The gap between consecutive free nodes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.InversePackets.DatumEstimates

/-- The relative gap speed between consecutive free nodes is at most the
next rate. The uncapped clock adds exactly its exceptional logarithm to the
logarithmic gap estimate. Source `02-flags.tex:298–322,429–487,793–829`. -/
theorem initialPath_adjacent_free_gap
    {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) (rules : FollowsFreeRules P)
    (l next : Fin k) (adjacent : (F.freeNode next).val = (F.freeNode l).val + 1)
    {u : ℝ} (late : P.start < u) (nextOne : 1 ≤ P.referenceLog (F.freeNode next) u)
    (clock : u - P.anchor ≤ P.referenceLog (F.freeNode next) u)
    (rates : ∀ i, 1 ≤ P.rate i u) (ordered : ∀ i j, i ≤ j → P.rate j u ≤ P.rate i u) :
    (P.rate (F.freeNode l) u - P.rate (F.freeNode next) u) /
        (P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u) ≤
        P.rate (F.freeNode next) u ∧
    ∀ x, P.uncappedAnchor (F.freeNode l) = some x →
      Real.log (1 + (P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u)) ≤
        Real.log (2 + x) + P.referenceLog (F.freeNode next) u := by
  obtain ⟨A, q, B, tuning, rule⟩ := rules
  by_cases capped : ∃ d child, CapOwner A (F.freeNode l) d child
  · obtain ⟨d, child, owner⟩ := capped
    have cappedRule := rule_capped ((rule l).on_domain A q P B tuning l) adjacent owner
    obtain ⟨_, _, positive, _, _, speed⟩ :=
      globalFreeNodeRule_capped_reference_estimates A q P B tuning l next child adjacent d owner
        (rule l) u late
    have nextBefore : F.freeNode next ≤ F.freeNode child := by
      have h := owner.2.2.1
      rw [Fin.lt_def] at h
      rw [Fin.le_def]
      omega
    refine ⟨?_, ?_⟩
    · apply (div_le_iff₀ positive).mpr
      calc
        _ ≤ _ * P.rate (F.freeNode child) u := (speed (rates _)).2
        _ ≤ _ := by
          rw [mul_comm (P.rate (F.freeNode next) u)]
          exact mul_le_mul_of_nonneg_left (ordered _ _ nextBefore) positive.le
    · intro x datum
      rw [cappedRule.uncapped] at datum
      cases datum
  · obtain ⟨inputPositive, input, _⟩ :=
      rule_uncapped ((rule l).on_domain A q P B tuning l) adjacent capped
    obtain ⟨gap, positive, jet, _⟩ :=
      globalFreeNodeRule_uncapped_reference_controls A q P B tuning l next adjacent capped (rule l) u late
    have speed : P.rate (F.freeNode l) u - P.rate (F.freeNode next) u =
        P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u := by
      unfold FreePath.rate
      rw [← deriv_sub ((P.referenceLog_smooth _).differentiable (by simp) u)
        ((P.referenceLog_smooth _).differentiable (by simp) u)]
      exact jet
    refine ⟨?_, ?_⟩
    · rw [speed, div_self positive.ne']
      exact rates _
    · intro x datum
      have eq := Option.some.inj (datum.symm.trans input)
      subst x
      have h := initialExceptional_log_gap (B := 0) positive.le nextOne inputPositive.le
        (by norm_num) clock (by simpa only [zero_mul, zero_add, expGap] using gap.le)
      simpa only [add_zero, Real.log_one, one_mul] using h

#print axioms initialPath_adjacent_free_gap

end Hilbert16.FramePolynomial.ChartRoomAssembly
