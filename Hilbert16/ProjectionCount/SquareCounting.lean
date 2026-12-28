import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.BlockDerivative
import Hilbert16.ProjectionCount.FiberPersistence
import Hilbert16.ProjectionCount.MultiplierComponentCount
import Hilbert16.ProjectionCount.SquareBaseCase
import Hilbert16.ProjectionCount.SquareFibers
/-!
# Uniform counting for regular square analytic systems

Induction on the parameter dimension applies absolute zero closure to the
regular multiplier system. The generic bound extends to exceptional
parameters by persistence of finite selections of regular solutions.
-/

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem

/-- Absolute zero closure gives a uniform component bound for every regular
square open analytic system, with arbitrary parameter dimension. -/
theorem square_uniformComponentBound {a n : ℕ} (S : OpenSystem a n n)
    (hreg : S.RowRegular) (hS : S.AbsoluteZeroClosure) : S.UniformComponentBound := by
  suffices ∀ (a n : ℕ) (S : OpenSystem a n n), S.RowRegular →
      S.AbsoluteZeroClosure → S.UniformComponentBound from this a n S hreg hS
  intro a
  induction a with
  | zero =>
      intro n S hreg hS
      exact square_zeroParameter_uniformComponentBound S hreg hS
  | succ b ih =>
      intro n S hreg hS
      obtain ⟨N, hN⟩ := exists_ae_square_fiber_bound_of_lower_parameter_bound S hreg hS ih
      apply (square_uniformComponentBound_iff S hreg).mpr
      refine ⟨N, ?_⟩
      intro q
      obtain ⟨⟨p, t⟩, hq⟩ := (appendCoordinates b 1).surjective q
      change Fin.append p t = q at hq
      rw [← hq]
      exact square_fiber_bound_of_ae_retained S hreg N hN p t

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.square_uniformComponentBound
