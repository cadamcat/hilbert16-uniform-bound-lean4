import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Pending.GlobalFreeRuleRestriction
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.ChartRoomContinuation.InitialDependentVerticalJets
import Hilbert16.ChartRoomContinuation.InitialFreeAdjacentVerticalJets
import Hilbert16.ChartRoomContinuation.InitialFreeBoundaryVerticalJets
import Hilbert16.ChartRoomContinuation.InitialVerticalJetColumns
import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.Rules
import Hilbert16.FlagPaths.VertCalc
/-! # The descending step for vertical logarithm jets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- At one node, a new vertical jet cap follows from the caps at all later
nodes. The four formulas use the same actual chart logarithms on the
vertical slice of the node being estimated.
Source: `02-flags.tex:288–407,409–492`. -/
theorem initialVerticalNode_step_exists {m k : ℕ} {F : FlagSignature m k} (i : Fin m)
    {J K M : ℝ} (realCap : 0 ≤ J) (verticalCap : 0 ≤ K) (backgroundCap : 0 ≤ M) (p q : ℕ) :
    ∃ (C floor : ℝ) (power : ℕ), 0 ≤ C ∧
      ∀ (P : FreePath F) (D : BandDetermination P) (u : ℝ) (fraction : Fin m → ℝ),
        InitialVerticalJetColumn P D u J M p fraction →
        (∀ l, max 1 floor ≤ P.referenceLog l u) →
        (∀ l s, l < s → max 1 floor ≤ P.referenceLog l u - P.referenceLog s u) →
        let U := initialVerticalSegment P i u
        let L := fun l => initialVerticalLog D l u
        (∀ l, i < l → VJ 2 (K * P.referenceLog l u * plog q (P.referenceLog l u)) (L l) U) →
        (∀ l, i < l → ∀ w ∈ U,
          |(L l w).re - P.referenceLog l u| ≤ 1 / 4 ∧
          |(L l w).im - w * P.rate l u| ≤ 1 / 4 ∧
          ‖deriv (L l) w - Complex.I * (P.rate l u : ℂ)‖ ≤ P.rate l u / 4) →
        VJ 2 (C * P.referenceLog i u * plog power (P.referenceLog i u)) (L i) U := by
  by_cases free : i ∈ Set.range F.freeNode
  · obtain ⟨l, rfl⟩ := free
    by_cases next : (F.freeNode l).val + 1 < m
    · let j : Fin m := ⟨(F.freeNode l).val + 1, next⟩
      have ordered : F.freeNode l < j := Fin.lt_def.mpr (Nat.lt_succ_self _)
      by_cases nextFree : j ∈ Set.range F.freeNode
      · obtain ⟨l', nextEq⟩ := nextFree
        have adjacent : (F.freeNode l').val = (F.freeNode l).val + 1 := congrArg Fin.val nextEq
        obtain ⟨C, floor, power, nonnegative, bound⟩ :=
          initialFreeAdjacent_vertical_jets_exists realCap verticalCap p q
        refine ⟨C, floor, power, nonnegative, ?_⟩
        intro P D u fraction data logs gaps U L jets closeness
        have later : F.freeNode l < F.freeNode l' := nextEq.symm ▸ ordered
        exact (bound P data.rules D l l' adjacent u data.past (data.inside _) ((le_max_right _ _).trans (logs _))
          ((le_max_left _ _).trans (gaps _ _ later)) (data.rates _) (data.realGap _ _ later)
          (fun s _ => (le_max_right _ _).trans (logs s)) (fun s _ => data.rates s)
          (fun s _ => data.second s) (data.smooth _) jets closeness).1
      · obtain ⟨C, floor, power, nonnegative, bound⟩ :=
          initialFreeBoundary_vertical_jets_exists F verticalCap 2 q (by norm_num)
        refine ⟨C, floor, power, nonnegative, ?_⟩
        intro P D u fraction data logs gaps U L jets closeness
        exact bound P data.rules u data.past D l j rfl nextFree (data.inside _)
          (fun s _ => (le_max_right _ _).trans (logs s)) (data.rates _)
          (fun s _ => (data.atZero s).1) (fun s _ => data.smooth _ s) jets
    · have last : (F.freeNode l).val + 1 = m := by have := (F.freeNode l).isLt; omega
      refine ⟨1, 1, 0, zero_le_one, ?_⟩
      intro P D u fraction data logs gaps U L jets closeness
      obtain ⟨A, q₀, B, tuning, rule⟩ := data.rules
      have formula := rule_last ((rule l).on_domain A q₀ P B tuning l) last
      have smallest : F.freeNode l = P.smallestNode := Fin.ext (by have := P.smallest_last; omega)
      have real : P.referenceLog (F.freeNode l) u = Real.exp u := by rw [smallest, P.smallest_log u data.past]
      have same : EqOn (L (F.freeNode l)) (vexp 1 u) U := by
        intro w hw
        let z := (u : ℂ) + Complex.I * w
        have mem := data.inside (F.freeNode l) w hw
        change D.logarithm (F.freeNode l) z = _
        rw [D.free_identity z mem.1 l, formula.1 z mem.2]
        simp [vexp, z]
      have openU : IsOpen U := isOpen_Ioo
      have bound := VJ.congr openU same (vexp_jets (S := 2) 1 u U)
      simpa only [abs_one, one_mul, real, plog, pow_zero, mul_one] using bound
  · obtain ⟨C, floor, power, nonnegative, bound⟩ :=
      initialDependent_vertical_jets_exists free verticalCap backgroundCap q 2
    refine ⟨C, floor, power, nonnegative, ?_⟩
    intro P D u fraction data logs gaps U L jets closeness
    refine bound P u data.past (fun l => (le_max_right _ _).trans (logs l))
      (fun l s ls => (le_max_right _ _).trans (gaps l s ls)) data.rates data.ordered
      (data.backgroundValue i) (data.backgroundRate i) isOpen_Ioo L
      (fun w => D.background ((u : ℂ) + Complex.I * w) i) (data.smooth i)
      (data.backgroundSmooth i i) jets ?_ (data.backgroundJets i i) (data.dependency i i free)
    intro l after w hw
    have err := (abs_le.mp (closeness l after w hw).1).2
    linarith only [err]

#print axioms initialVerticalNode_step_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
