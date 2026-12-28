import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.BlockDerivative
import Hilbert16.ProjectionCount.GeneratedSubstitution
import Hilbert16.ProjectionCount.SquareFibers
/-!
# Counting square systems without parameters

Absolute zero closure already implies finiteness of the isolated original
zeros. For a regular square system without parameters every fiber point is
isolated in the full ambient space, giving the base of parameter induction.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem Set

/-- The empty generated extension tests isolation of the original zero locus. -/
theorem finite_isolatedPoints_original_zeros {a n m : ℕ} (S : OpenSystem a n m)
    (hS : S.AbsoluteZeroClosure) : (isolatedPoints S.zeros).Finite := by
  let G : Generated S 0 := ⟨[], []⟩
  have hzero : G.zeros = S.zeros := by
    ext z
    have ho : S.original 0 z = z := by
      ext j
      simp [original]
    simp [G, Generated.zeros, Generated.domain, zeros, ho]
  simpa only [hzero] using hS 0 G

/-- Appending the unique empty parameter block is an ambient linear equivalence. -/
def emptyParameterCoordinates (n : ℕ) : Space n ≃L[ℝ] Space (0 + n) :=
  (ContinuousLinearEquiv.uniqueProd ℝ (Space n) (Space 0)).symm.trans
    (appendCoordinates 0 n)

theorem emptyParameterCoordinates_apply {n : ℕ} (p : Space 0) (x : Space n) :
    emptyParameterCoordinates n x = Fin.append p x := by
  change Fin.append default x = Fin.append p x
  rw [Subsingleton.elim (default : Space 0) p]

theorem zeroParameter_fiber_eq_preimage {n m : ℕ} (S : OpenSystem 0 n m) (p : Space 0) :
    S.fiber p = emptyParameterCoordinates n ⁻¹' S.zeros := by
  ext x
  change Fin.append p x ∈ S.zeros ↔ emptyParameterCoordinates n x ∈ S.zeros
  rw [emptyParameterCoordinates_apply p]

/-- A regular square system without parameters has a finite fiber. -/
theorem square_zeroParameter_fiber_finite {n : ℕ} (S : OpenSystem 0 n n)
    (hreg : S.RowRegular) (hS : S.AbsoluteZeroClosure) (p : Space 0) :
    (S.fiber p).Finite := by
  have hi : (isolatedPoints (S.fiber p)).Finite := by
    rw [zeroParameter_fiber_eq_preimage S p]
    exact finite_isolatedPoints_preimage_homeomorph (emptyParameterCoordinates n).toHomeomorph _
      (finite_isolatedPoints_original_zeros S hS)
  have heq : isolatedPoints (S.fiber p) = S.fiber p := by
    ext x
    exact ⟨fun hx => hx.1, square_fiber_isIsolated S hreg p x⟩
  rwa [heq] at hi

/-- The zero-parameter base case for uniform square-system component counting. -/
theorem square_zeroParameter_uniformComponentBound {n : ℕ} (S : OpenSystem 0 n n)
    (hreg : S.RowRegular) (hS : S.AbsoluteZeroClosure) : S.UniformComponentBound := by
  obtain ⟨N, hN⟩ := (square_zeroParameter_fiber_finite S hreg hS (0 : Space 0)).exists_encard_eq_coe
  refine ⟨N, fun p => ?_⟩
  have hp : p = (0 : Space 0) := Subsingleton.elim _ _
  rw [hp, square_fiber_components_encard S hreg, hN]

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.finite_isolatedPoints_original_zeros
#print axioms Hilbert16.ProjectionCount.square_zeroParameter_fiber_finite
#print axioms Hilbert16.ProjectionCount.square_zeroParameter_uniformComponentBound
