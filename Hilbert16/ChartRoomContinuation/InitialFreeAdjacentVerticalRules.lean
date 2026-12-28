import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Pending.GlobalFreeRuleRestriction
import Hilbert16.ChartRoomContinuation.InitialAdjacentFreeGap
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Rules
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalCapReferences
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalUncappedReferences
/-! # The real and vertical formulas for a free adjacent gap -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.InversePackets.DatumEstimates

/-- The selected chart uses the same positive input in the real gap and
in its vertical slice. For a capped gap the two formulas also use the same
positive tuning and the same later free child.
Source: `02-flags.tex:298–322,389–407,426–487`. -/
theorem initialFreeAdjacent_vertical_rules {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (rules : FollowsFreeRules P) (D : BandDetermination P)
    (l next : Fin k) (adjacent : (F.freeNode next).val = (F.freeNode l).val + 1)
    (u : ℝ) (U : Set ℝ)
    (inside : ∀ w ∈ U, (u : ℂ) + Complex.I * w ∈ D.domain ∩ P.domain) :
    let i := F.freeNode l
    let j := F.freeNode next
    let realGap := fun v => P.referenceLog i v - P.referenceLog j v
    let verticalGap := fun w => initialVerticalLog D i u w - initialVerticalLog D j u w
    (∃ x : ℝ, 0 < x ∧
      (∀ v, P.start < v → realGap v = expGap x P.anchor v) ∧
      EqOn verticalGap (vexp x (u - P.anchor)) U) ∨
    (∃ (x τ : ℝ) (child : Fin k), 0 < x ∧ 0 < τ ∧ i < F.freeNode child ∧
      (∀ v, P.start < v → realGap v = capFun x P.anchor τ (P.referenceLog (F.freeNode child)) v) ∧
      let X := vexp x (u - P.anchor)
      let Y := fun w => (τ : ℂ) * Complex.exp (initialVerticalLog D (F.freeNode child) u w)
      EqOn verticalGap (fun w => Y w * (1 - Complex.exp (-(X w / Y w)))) U) := by
  dsimp only
  obtain ⟨A, q, B, tuning, rule⟩ := rules
  have asRule := (rule l).on_domain A q P B tuning l
  have clock (w : ℝ) : (u : ℂ) + Complex.I * w - (P.anchor : ℂ) =
      ((u - P.anchor : ℝ) : ℂ) + Complex.I * w := by
    push_cast
    ring
  by_cases capped : ∃ d child, CapOwner A (F.freeNode l) d child
  · obtain ⟨d, child, owner⟩ := capped
    let x := capInput (gapAt A q (F.freeNode l) (F.freeNode next))
      (tuning l * A.scale q (F.freeNode child))
    have capRule := rule_capped asRule adjacent owner
    refine Or.inr ⟨x, tuning l, child, capRule.input_pos, capRule.tuning_pos, owner.2.2.1, ?_, ?_⟩
    · intro v hv
      exact (globalFreeNodeRule_capped_reference_estimates A q P B tuning l next child
        adjacent d owner (rule l) v hv).1
    · intro w hw
      let z := (u : ℂ) + Complex.I * w
      have mem := inside w hw
      change D.logarithm (F.freeNode l) z - D.logarithm (F.freeNode next) z = _
      rw [D.free_identity z mem.1 l, D.free_identity z mem.1 next]
      have formula := capRule.formula z mem.2
      dsimp only at formula
      rw [show z - (P.anchor : ℂ) = _ from clock w] at formula
      have childLog : P.freeLog z child = initialVerticalLog D (F.freeNode child) u w :=
        (D.free_identity z mem.1 child).symm
      rw [childLog] at formula
      rw [formula, add_sub_cancel_left]
      rfl
  · let x := gapAt A q (F.freeNode l) (F.freeNode next)
    obtain ⟨positive, _, formula⟩ := rule_uncapped asRule adjacent capped
    refine Or.inl ⟨x, positive, ?_, ?_⟩
    · intro v hv
      exact (globalFreeNodeRule_uncapped_reference_controls A q P B tuning l next adjacent capped
        (rule l) v hv).1
    · intro w hw
      let z := (u : ℂ) + Complex.I * w
      have mem := inside w hw
      change D.logarithm (F.freeNode l) z - D.logarithm (F.freeNode next) z = _
      rw [D.free_identity z mem.1 l, D.free_identity z mem.1 next, formula z mem.2,
        add_sub_cancel_left, show z - (P.anchor : ℂ) = _ from clock w]
      rfl

#print axioms initialFreeAdjacent_vertical_rules

end Hilbert16.FramePolynomial.ChartRoomAssembly
