import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
/-! # Global continuation rules of the entire one-node clock -/

noncomputable section

namespace Hilbert16.Blueprint

/-- An entire exponential free logarithm with no uncapped-anchor metadata
obeys the last-node continuation rule. Choose singleFreeSequence, index zero,
backstep zero and zero tuning. Every free index is zero; select the first
branch of GlobalFreeNodeRule and use the two supplied global identities.
Source: 02-flags.tex:288–294,429–487; 03-separation.tex:106–112. -/
theorem followsFreeRules_single_exp (P : FreePath singleFreeSignature)
    (hfree : ∀ z : ℂ, P.freeLog z 0 = Complex.exp z)
    (hnone : P.uncappedAnchor 0 = none) : FollowsFreeRules P := by
  refine ⟨singleFreeSequence, 0, 0, fun _ => 0, ?_⟩
  intro l
  have hl : l = 0 := Subsingleton.elim l 0
  subst hl
  exact Or.inl ⟨by simp [singleFreeSignature],
    fun z => ⟨hfree z, by simpa [singleFreeSignature] using hnone⟩⟩

end Hilbert16.Blueprint
