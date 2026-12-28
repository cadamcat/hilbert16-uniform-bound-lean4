import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Pending.GlobalFreeRuleRestriction
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.ChartRoomContinuation.InitialFreeAdjacentPolynomialJets
import Hilbert16.ChartRoomContinuation.InitialFreeBoundaryPolynomialJets
import Hilbert16.ChartRoomContinuation.InitialVerticalJetColumns
import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.Rules
import Hilbert16.FlagPaths.VertCalc
/-! # The finite-order vertical jet step at a free node -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- At a free node, bounds at all later free nodes suffice for finite-order
vertical jets. The actual free continuation is the last exponential, an
adjacent free rule, or a boundary tower.
Source: `02-flags.tex:288–407,426–492`. -/
theorem initialFreeVertical_polynomial_step_exists {m k : ℕ} {F : FlagSignature m k} (l : Fin k)
    {J K : ℝ} (realCap : 0 ≤ J) (verticalCap : 0 ≤ K) (N p q : ℕ) (order : 1 ≤ N) :
    ∃ (C floor : ℝ) (power : ℕ), 0 ≤ C ∧
      ∀ (P : FreePath F) (D : BandDetermination P) (u M : ℝ) (fraction : Fin m → ℝ),
        InitialVerticalJetColumn P D u J M p fraction →
        (∀ l, max 1 floor ≤ P.referenceLog l u) →
        (∀ l s, l < s → max 1 floor ≤ P.referenceLog l u - P.referenceLog s u) →
        let i := F.freeNode l
        let U := initialVerticalSegment P i u
        let L := fun s => initialVerticalLog D s u
        (∀ a : Fin k, i < F.freeNode a →
          VJ N (K * (P.referenceLog (F.freeNode a) u) ^ q) (L (F.freeNode a)) U) →
        (∀ a : Fin k, i < F.freeNode a → ∀ w ∈ U,
          |(L (F.freeNode a) w).re - P.referenceLog (F.freeNode a) u| ≤ 1 / 4 ∧
          |(L (F.freeNode a) w).im - w * P.rate (F.freeNode a) u| ≤ 1 / 4) →
        VJ N (C * (P.referenceLog i u) ^ power) (L i) U := by
  by_cases next : (F.freeNode l).val + 1 < m
  · let j : Fin m := ⟨(F.freeNode l).val + 1, next⟩
    have ordered : F.freeNode l < j := Fin.lt_def.mpr (Nat.lt_succ_self _)
    by_cases nextFree : j ∈ Set.range F.freeNode
    · obtain ⟨l', nextEq⟩ := nextFree
      have adjacent : (F.freeNode l').val = (F.freeNode l).val + 1 := congrArg Fin.val nextEq
      obtain ⟨C, floor, power, nonnegative, bound⟩ :=
        initialFreeAdjacent_vertical_polynomial_exists realCap verticalCap N p q
      refine ⟨C, floor, power, nonnegative, ?_⟩
      intro P D u M fraction data logs gaps i U L jets closeness
      have later : i < F.freeNode l' := nextEq.symm ▸ ordered
      exact bound P data.rules D l l' adjacent u data.past (data.inside _) ((le_max_right _ _).trans (logs _))
        ((le_max_left _ _).trans (gaps _ _ later)) (data.rates _) (data.realGap _ _ later)
        (fun s _ => (le_max_left _ _).trans (logs s))
        (fun s after => by linarith only [(le_max_left _ _).trans (gaps i s after)])
        (fun s _ => by linarith only [(le_max_left _ _).trans (logs s), data.rates s])
        (data.smooth _) jets closeness
    · obtain ⟨C, floor, power, nonnegative, bound⟩ :=
        initialFreeBoundary_vertical_polynomial_exists F verticalCap N q order
      refine ⟨C, floor, power, nonnegative, ?_⟩
      intro P D u M fraction data logs gaps i U L jets closeness
      exact bound P data.rules u data.past D l j rfl nextFree (data.inside _)
        ((le_max_left _ _).trans (logs i)) (fun s _ => (le_max_right _ _).trans (logs s)) (data.rates _)
        (fun s _ => (data.atZero s).1) (fun s _ => data.smooth _ s) jets
  · have last : (F.freeNode l).val + 1 = m := by have := (F.freeNode l).isLt; omega
    refine ⟨1, 1, 1, zero_le_one, ?_⟩
    intro P D u M fraction data logs gaps i U L jets closeness
    obtain ⟨A, q₀, B, tuning, rule⟩ := data.rules
    have formula := rule_last ((rule l).on_domain A q₀ P B tuning l) last
    have smallest : F.freeNode l = P.smallestNode := Fin.ext (by have := P.smallest_last; omega)
    have real : P.referenceLog i u = Real.exp u := by change P.referenceLog (F.freeNode l) u = _; rw [smallest, P.smallest_log u data.past]
    have same : EqOn (L i) (vexp 1 u) U := by
      intro w hw
      let z := (u : ℂ) + Complex.I * w
      have mem := data.inside i w hw
      change D.logarithm (F.freeNode l) z = _
      rw [D.free_identity z mem.1 l, formula.1 z mem.2]
      simp [vexp, z]
    have openU : IsOpen U := isOpen_Ioo
    have bound : VJ N (|(1 : ℝ)| * Real.exp u) (L i) U :=
      VJ.congr openU same (vexp_jets (S := N) 1 u U)
    simpa only [abs_one, one_mul, real, pow_one] using bound

#print axioms initialFreeVertical_polynomial_step_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
