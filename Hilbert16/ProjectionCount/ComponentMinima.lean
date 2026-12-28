import Mathlib.Topology.Order.Compact
import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.Barrier
import Hilbert16.ProjectionCount.BlockDerivative
/-!
# Minimum attainment on equation components

Compact sublevels of tilted barriers remain compact after relatively closed
restrictions. In particular, every connected component of an equation slice
contains a minimum, including slices that fix only some parameter coordinates.
-/

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem
open Set Topology

/-- Relative closedness preserves compact sublevels. -/
theorem isCompact_sublevel_of_relatively_closed
    {X : Type*} [TopologicalSpace X] {U s : Set X} {f : X → ℝ}
    (hsU : s ⊆ U) (hs : IsClosed ((Subtype.val : U → X) ⁻¹' s))
    (hf : ∀ R : ℝ, IsCompact {x | x ∈ U ∧ f x ≤ R}) (R : ℝ) :
    IsCompact {x | x ∈ s ∧ f x ≤ R} := by
  obtain ⟨D, hD, hDs⟩ := IsInducing.subtypeVal.isClosed_iff.mp hs
  have hset : {x | x ∈ s ∧ f x ≤ R} = {x | x ∈ U ∧ f x ≤ R} ∩ D := by
    ext x
    constructor
    · intro hx
      refine ⟨⟨hsU hx.1, hx.2⟩, ?_⟩
      have hh : (⟨x, hsU hx.1⟩ : U) ∈ (Subtype.val : U → X) ⁻¹' D := by
        rw [hDs]
        exact hx.1
      exact hh
    · intro hx
      have hh : (⟨x, hx.1.1⟩ : U) ∈ (Subtype.val : U → X) ⁻¹' D := hx.2
      rw [hDs] at hh
      exact ⟨hh, hx.1.2⟩
  rw [hset]
  exact (hf R).inter_right hD

/-- One compact sublevel through any point suffices to attain the global minimum. -/
theorem exists_isMinOn_of_compact_sublevels
    {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → ℝ}
    (hs : s.Nonempty) (hf : ContinuousOn f s)
    (hc : ∀ R : ℝ, IsCompact {x | x ∈ s ∧ f x ≤ R}) :
    ∃ x ∈ s, IsMinOn f s x := by
  obtain ⟨x₀, hx₀⟩ := hs
  obtain ⟨x, hx, hmin⟩ := (hc (f x₀)).exists_isMinOn
    ⟨x₀, hx₀, le_rfl⟩ (hf.mono fun _ h => h.1)
  refine ⟨x, hx.1, isMinOn_iff.mpr fun y hy => ?_⟩
  by_cases hle : f y ≤ f x₀
  · exact hmin ⟨hy, hle⟩
  · exact (hmin ⟨hx₀, le_rfl⟩).trans (le_of_not_ge hle)

/-- A component of a relatively closed set is itself relatively closed. -/
theorem connectedComponentIn_relatively_closed
    {X : Type*} [TopologicalSpace X] {U s : Set X}
    (hs : IsClosed ((Subtype.val : U → X) ⁻¹' s)) {x : X} (hx : x ∈ s) :
    IsClosed ((Subtype.val : U → X) ⁻¹' connectedComponentIn s x) := by
  obtain ⟨D, hD, hcomp⟩ := IsInducing.subtypeVal.image_eq_isClosed_inter_range
    (show IsClosed (connectedComponent (⟨x, hx⟩ : s)) from isClosed_connectedComponent)
  have heq : connectedComponentIn s x = D ∩ s := by
    rw [connectedComponentIn_eq_image hx, hcomp, Subtype.range_coe]
  rw [heq, preimage_inter]
  exact (hD.preimage continuous_subtype_val).inter hs

/-- A continuous function with compact sublevels attains its minimum on every
component of every relatively closed restriction. -/
theorem exists_isMinOn_component_of_compact_sublevels
    {X : Type*} [TopologicalSpace X] {U s : Set X} {f : X → ℝ}
    (hsU : s ⊆ U) (hs : IsClosed ((Subtype.val : U → X) ⁻¹' s))
    (hf : ContinuousOn f U) (hc : ∀ R : ℝ, IsCompact {x | x ∈ U ∧ f x ≤ R})
    {x : X} (hx : x ∈ s) :
    ∃ y ∈ connectedComponentIn s x, IsMinOn f (connectedComponentIn s x) y := by
  have hsub : connectedComponentIn s x ⊆ U := (connectedComponentIn_subset s x).trans hsU
  exact exists_isMinOn_of_compact_sublevels ⟨x, mem_connectedComponentIn hx⟩
    (hf.mono hsub) (isCompact_sublevel_of_relatively_closed hsub
      (connectedComponentIn_relatively_closed hs hx) hc)

/-- A closed embedding pulls compact barrier sublevels back to a parameter slice. -/
theorem tiltedBarrier_minimum_on_slice_component
    {a n m : ℕ} (S : OpenSystem a n m) (ell : Space (a + n))
    {X : Type*} [TopologicalSpace X] (ι : X → Space (a + n))
    (hι : IsClosedEmbedding ι) {s : Set X}
    (hsU : s ⊆ ι ⁻¹' S.domain)
    (hs : IsClosed ((Subtype.val : (ι ⁻¹' S.domain) → X) ⁻¹' s))
    {x : X} (hx : x ∈ s) :
    ∃ y ∈ connectedComponentIn s x,
      IsMinOn (fun z => tiltedBarrier S ell (ι z)) (connectedComponentIn s x) y := by
  apply exists_isMinOn_component_of_compact_sublevels hsU hs
    ((tiltedBarrier_analytic S ell).continuousOn.comp hι.continuous.continuousOn
      (fun _ hz => hz)) _ hx
  intro R
  exact hι.isCompact_preimage (tiltedBarrier_sublevel_isCompact S ell R)

/-- The equation locus is relatively closed in every continuous parameter slice. -/
theorem equation_slice_relatively_closed
    {a n m : ℕ} (S : OpenSystem a n m)
    {X : Type*} [TopologicalSpace X] (ι : X → Space (a + n)) (hι : Continuous ι) :
    IsClosed ((Subtype.val : (ι ⁻¹' S.domain) → X) ⁻¹' (ι ⁻¹' S.zeros)) := by
  have hF : ContinuousOn (fun x => S.equation (ι x)) (ι ⁻¹' S.domain) :=
    S.equation_analytic.continuousOn.comp hι.continuousOn (fun _ hx => hx)
  have heq : (Subtype.val : (ι ⁻¹' S.domain) → X) ⁻¹' (ι ⁻¹' S.zeros) =
      (fun z : (ι ⁻¹' S.domain) => S.equation (ι z)) ⁻¹' {0} := by
    ext z
    simp only [mem_preimage, zeros, mem_ofPred_eq, mem_singleton_iff]
    exact and_iff_right z.property
  rw [heq]
  exact isClosed_singleton.preimage hF.domRestrict

/-- Every component of an equation slice contains a minimum of any fixed tilt. -/
theorem tiltedBarrier_minimum_on_equation_slice_component
    {a n m : ℕ} (S : OpenSystem a n m) (ell : Space (a + n))
    {X : Type*} [TopologicalSpace X] (ι : X → Space (a + n))
    (hι : IsClosedEmbedding ι) {x : X} (hx : x ∈ ι ⁻¹' S.zeros) :
    ∃ y ∈ connectedComponentIn (ι ⁻¹' S.zeros) x,
      IsMinOn (fun z => tiltedBarrier S ell (ι z))
        (connectedComponentIn (ι ⁻¹' S.zeros) x) y :=
  tiltedBarrier_minimum_on_slice_component S ell ι hι (fun _ hz => hz.1)
    (equation_slice_relatively_closed S ι hι.continuous) hx

/-- Fixing a parameter block gives a closed embedding into the full coordinates. -/
theorem append_isClosedEmbedding {a n : ℕ} (p : Space a) :
    IsClosedEmbedding (fun x : Space n => Fin.append p x) := by
  have hp : IsClosedEmbedding (Prod.mk p : Space n → Space a × Space n) := by
    refine ⟨isEmbedding_prodMkRight p, ?_⟩
    have hrange : range (Prod.mk p : Space n → Space a × Space n) =
        Prod.fst ⁻¹' {p} := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        rfl
      · intro hz
        exact ⟨z.2, Prod.ext hz.symm rfl⟩
    rw [hrange]
    exact isClosed_singleton.preimage continuous_fst
  exact (appendCoordinates a n).toHomeomorph.isClosedEmbedding.comp hp

/-- Every geometric component of a parameter fiber contains a minimum. -/
theorem tiltedBarrier_fiber_component_minimum
    {a n m : ℕ} (S : OpenSystem a n m) (p : Space a) (ell : Space (a + n))
    {C : Set (Space n)} (hC : C ∈ components (S.fiber p)) :
    ∃ x ∈ C, IsMinOn (fun z => tiltedBarrier S ell (Fin.append p z)) C x := by
  obtain ⟨x, hx, rfl⟩ := hC
  exact tiltedBarrier_minimum_on_equation_slice_component S ell
    (fun z => Fin.append p z) (append_isClosedEmbedding p) hx

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.isCompact_sublevel_of_relatively_closed
#print axioms Hilbert16.ProjectionCount.exists_isMinOn_of_compact_sublevels
#print axioms Hilbert16.ProjectionCount.connectedComponentIn_relatively_closed
#print axioms Hilbert16.ProjectionCount.tiltedBarrier_minimum_on_equation_slice_component
#print axioms Hilbert16.ProjectionCount.tiltedBarrier_fiber_component_minimum
