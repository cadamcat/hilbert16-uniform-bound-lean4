import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Monoid
import Hilbert16.Preparation.GraphPartitions
import Hilbert16.Preparation.CylinderPartitions
import Hilbert16.Preparation.DefinablePolynomialFamilies
/-!
# Constant-sign partitions for polynomial families

A continuous function on a preconnected set is of constant sign if it is
everywhere zero or nowhere zero. A root-compatible analytic partition
therefore gives constant signs when its root window contains all real roots.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology BigOperators

/-- A continuous function on a preconnected set has constant sign if it is identically zero
or never zero there. -/
theorem hasConstantSign_of_isPreconnected {α : Type} [TopologicalSpace α]
    {S : Set α} {f : α → ℝ} (hS : IsPreconnected S) (hf : ContinuousOn f S)
    (hzero : (∀ x ∈ S, f x = 0) ∨ ∀ x ∈ S, f x ≠ 0) :
    HasConstantSign f S := by
  classical
  rcases hzero with hzero | hne
  · exact Or.inr (Or.inl hzero)
  by_cases hneg : ∃ a ∈ S, f a < 0
  · left
    obtain ⟨a, ha, hfa⟩ := hneg
    intro b hb
    by_contra hfb
    have hfb' : 0 ≤ f b := le_of_not_gt hfb
    obtain ⟨x, hx, hfx⟩ := hS.intermediate_value ha hb hf ⟨hfa.le, hfb'⟩
    exact hne x hx hfx
  · right
    right
    intro b hb
    have hfb : ¬ f b < 0 := fun h => hneg ⟨b, hb, h⟩
    exact lt_of_le_of_ne (le_of_not_gt hfb) (hne b hb).symm

end Hilbert16.Preparation
