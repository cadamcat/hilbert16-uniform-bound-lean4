import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.OneScaleClockTransfer
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
/-! # The one-scale source clock follows the free continuation rules -/

noncomputable section

namespace Hilbert16.Blueprint

/- Source: 02-flags.tex:288–294; 04-calculus.tex:663–694.
Witness: `singleFreeSequence` (PathEstimateWitness.lean), index 0, backstep 0,
tuning 0. Every node is the only free node, which is last, so take the first
alternative of `GlobalFreeNodeRule`: the node value is 0 (`Subsingleton.elim`
on `Fin 1`, as in `ChildIsolation.sourceFreePath_lastFreeRule`), the free
logarithm is `Complex.exp z` at every `z` and there is no uncapped anchor
(`simp [sourceFreePath]`). -/
theorem followsFreeRules_sourceFreePath (start anchor : ℝ) (hanchor : start < anchor) :
    FollowsFreeRules (sourceFreePath start anchor hanchor) := by
  refine ⟨singleFreeSequence, 0, 0, fun _ => 0, ?_⟩
  intro l
  have hl : l = 0 := Subsingleton.elim _ _
  subst l
  refine Or.inl ⟨?_, ?_⟩
  · have hnode : singleFreeSignature.freeNode (0 : Fin 1) = 0 :=
      Subsingleton.elim _ _
    rw [hnode]
    rfl
  · intro z
    constructor
    · simp [sourceFreePath]
    · simp [sourceFreePath]

end Hilbert16.Blueprint
