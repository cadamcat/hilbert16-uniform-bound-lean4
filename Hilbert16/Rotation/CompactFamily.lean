import Mathlib.Topology.Compactness.Compact
/-! # Uniform containment of compact continuous families -/

namespace Hilbert16.Rotation

open Set Filter
open scoped Topology

universe u v w

variable {A : Type u} {B : Type v} {E : Type w}
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E]

/-- Continuity at every point of one compact fiber gives uniform containment in an open set
for all sufficiently near parameters. -/
theorem eventually_forall_mem_of_compact_fiber {f : A × B → E} {a : A} {K : Set B}
    {U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hf : ∀ t ∈ K, ContinuousAt f (a, t)) (hinside : ∀ t ∈ K, f (a, t) ∈ U) :
    ∀ᶠ a' in 𝓝 a, ∀ t ∈ K, f (a', t) ∈ U := by
  let W := interior (f ⁻¹' U)
  have hW : ({a} : Set A) ×ˢ K ⊆ W := by
    rintro ⟨a', t⟩ ⟨ha', ht⟩
    have heq : a' = a := mem_singleton_iff.mp ha'
    subst a'
    exact mem_interior_iff_mem_nhds.mpr ((hf t ht).eventually_mem (hU.mem_nhds (hinside t ht)))
  obtain ⟨N, M, hN, _, haN, hKM, hNM⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior hW
  filter_upwards [hN.mem_nhds (haN (mem_singleton a))] with a' ha'
  intro t ht
  exact (interior_subset (s := f ⁻¹' U)) (hNM ⟨ha', hKM ht⟩)

end Hilbert16.Rotation
