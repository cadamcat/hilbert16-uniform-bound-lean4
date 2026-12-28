import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.ProjectionCount.BlockDerivative
import Hilbert16.ProjectionCount.FiberComponentCount
import Hilbert16.ProjectionCount.RectangularCounting
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Uniform component bounds for regular open analytic systems

The zero-free-parameter slice is the original fiber with an empty coordinate
block prefixed. Removing that block transfers rectangular slice counting to
the component bound for the original system.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem Set

/-- A homeomorphism preserves the number of geometric connected components. -/
theorem components_encard_image_homeomorph {d e : ℕ}
    (E : Space d ≃ₜ Space e) (s : Set (Space d)) :
    (components (E '' s)).encard = (components s).encard := by
  have hset : components (E '' s) = (fun C => E '' C) '' components s := by
    ext C
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨connectedComponentIn s x, ⟨x, hx, rfl⟩, E.image_connectedComponentIn hx⟩
    · rintro ⟨C, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨E x, mem_image_of_mem E hx, E.image_connectedComponentIn hx⟩
  rw [hset]
  exact E.injective.image_injective.encard_image (components s)

/-- Prefixing an empty coordinate block is a continuous linear equivalence. -/
def emptyPrefixCoordinates (n : ℕ) : Space n ≃L[ℝ] Space (0 + n) :=
  (ContinuousLinearEquiv.uniqueProd ℝ (Space n) (Space 0)).symm.trans
    (appendCoordinates 0 n)

@[simp] theorem emptyPrefixCoordinates_apply {n : ℕ} (x : Space n) :
    emptyPrefixCoordinates n x = Fin.append (0 : Space 0) x := by
  change Fin.append default x = Fin.append (0 : Space 0) x
  congr 1

/-- With no free parameter coordinate, the equation slice is the original
fiber expressed with an empty prefix. -/
theorem equationSlice_zero_free_image {a n m : ℕ}
    (S : OpenSystem a n m) (p : Space a) :
    equationSlice a 0 S p = emptyPrefixCoordinates n '' S.fiber p := by
  have hp : Fin.append p (0 : Space 0) = p := by
    simpa using Fin.append_right_nil p (0 : Space 0) rfl
  have hmem (x : Space n) : emptyPrefixCoordinates n x ∈ equationSlice a 0 S p ↔
      x ∈ S.fiber p := by
    rw [emptyPrefixCoordinates_apply, mem_equationSlice_append_iff, hp]
  ext y
  obtain ⟨x, rfl⟩ := (emptyPrefixCoordinates n).surjective y
  constructor
  · intro hx
    exact ⟨x, (hmem x).mp hx, rfl⟩
  · rintro ⟨x', hx', hxy⟩
    have hxEq := (emptyPrefixCoordinates n).injective hxy
    simpa only [hxEq] using (hmem x').mpr hx'

/-- Absolute isolated-zero finiteness throughout the retained differential
closure gives a uniform finite component bound for every regular fiber. -/
theorem uniformComponentBound {a n m : ℕ} (S : OpenSystem a n m)
    (hrank : S.RowRegular) (hzero : S.AbsoluteZeroClosure) :
    S.UniformComponentBound := by
  obtain ⟨N, hN⟩ := equationSlice_uniformComponentBound (b := a) (r := 0) S hrank hzero
  refine ⟨N, fun p => ?_⟩
  have heq := components_encard_image_homeomorph
    (emptyPrefixCoordinates n).toHomeomorph (S.fiber p)
  change (components (emptyPrefixCoordinates n '' S.fiber p)).encard =
    (components (S.fiber p)).encard at heq
  rw [← equationSlice_zero_free_image S p] at heq
  rw [← heq]
  exact hN p

end Hilbert16.ProjectionCount

/-- Projection counting for full-row-rank open analytic systems.
Source: 11-counting.tex:22–204. -/
theorem Hilbert16.Blueprint.Packages.projection_count_proof {a n m : ℕ}
    (S : Hilbert16.Blueprint.OpenSystem a n m)
    (hrank : S.RowRegular) (hzero : S.AbsoluteZeroClosure) :
    S.UniformComponentBound :=
  Hilbert16.ProjectionCount.uniformComponentBound S hrank hzero

#print axioms Hilbert16.ProjectionCount.components_encard_image_homeomorph
#print axioms Hilbert16.ProjectionCount.equationSlice_zero_free_image
#print axioms Hilbert16.ProjectionCount.uniformComponentBound
#print axioms Hilbert16.Blueprint.Packages.projection_count_proof
