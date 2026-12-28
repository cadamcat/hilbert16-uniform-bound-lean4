import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.BlockDerivative
import Hilbert16.ProjectionCount.ComponentMultipliers
import Hilbert16.ProjectionCount.FiberComponentCount
import Hilbert16.ProjectionCount.MultiplierClosure
import Hilbert16.ProjectionCount.MultiplierExpressions
import Hilbert16.ProjectionCount.MultiplierRegularity
import Hilbert16.ProjectionCount.MultiplierSystem
import Hilbert16.ProjectionCount.MultiplierTilts
import Hilbert16.ProjectionCount.SquareFibers
/-!
# Counting equation components by multiplier solutions

Choose a tilted-barrier multiplier solution on every equation component.
Distinct components give distinct chosen points. For generic tilts and
retained parameters, these points belong to the regular multiplier system,
so a bound for that system bounds the original square fibers.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem Set MeasureTheory

/-- A geometric component is the component of any of its points. -/
theorem component_eq_connectedComponentIn_of_mem {d : ℕ} {M : Set (Space d)}
    {C : Set (Space d)} (hC : C ∈ components M) {x : Space d} (hx : x ∈ C) :
    C = connectedComponentIn M x := by
  obtain ⟨z, _, hCeq⟩ := hC
  exact hCeq.trans (connectedComponentIn_eq (hCeq ▸ hx))

/-- Append the multiplier block to arbitrary slice coordinates, retaining
the full original point and all fixed parameters. -/
theorem retainedMultiplierCoordinates_append_slice {b r n m : ℕ}
    (p : Space b) (y : Space (r + n)) (lam : Space m) :
    retainedMultiplierCoordinates b r n m (p, Fin.append y lam) =
      Fin.append (parameterSliceMap b r n p y) lam := by
  obtain ⟨⟨t, x⟩, hy⟩ := (appendCoordinates r n).surjective y
  change Fin.append t x = y at hy
  subst y
  rw [retainedMultiplierCoordinates_append, parameterSliceMap_append]

/-- The components of a regular square equation slice inject into its
unrestricted tilted multiplier solutions. -/
theorem square_equationSlice_components_encard_le_multiplierSolutions {b r n : ℕ}
    (S : OpenSystem (b + r) n n) (hreg : S.RowRegular) (p : Space b)
    (ell : Space (r + n)) :
    (components (equationSlice b r S p)).encard ≤
      ((fun u => retainedMultiplierCoordinates b r n n (p, u)) ⁻¹'
        (multiplierGenerated S (multiplierDirections b r n) ell).zeros).encard := by
  classical
  let M := equationSlice b r S p
  let T : Set (Space ((r + n) + n)) :=
    (fun u => retainedMultiplierCoordinates b r n n (p, u)) ⁻¹'
      (multiplierGenerated S (multiplierDirections b r n) ell).zeros
  have hex (C : components M) : ∃ y ∈ C.val, ∃ lam : Space n,
      Fin.append (parameterSliceMap b r n p y) lam ∈
        (multiplierGenerated S (multiplierDirections b r n) ell).zeros :=
    square_equationSlice_component_multiplier S hreg p ell C.property
  choose y hy using hex
  choose lam hsol using fun C => (hy C).2
  let f : components M → T := fun C =>
    ⟨Fin.append (y C) (lam C), by
      change retainedMultiplierCoordinates b r n n (p, Fin.append (y C) (lam C)) ∈
        (multiplierGenerated S (multiplierDirections b r n) ell).zeros
      rw [retainedMultiplierCoordinates_append_slice]
      exact hsol C⟩
  have hinj : Function.Injective f := by
    intro C D hCD
    have happ := congrArg Subtype.val hCD
    change Fin.append (y C) (lam C) = Fin.append (y D) (lam D) at happ
    have hyEq : y C = y D := by
      ext j
      simpa using congrFun happ (Fin.castAdd n j)
    apply Subtype.ext
    rw [component_eq_connectedComponentIn_of_mem C.property (hy C).1,
      component_eq_connectedComponentIn_of_mem D.property (hy D).1, hyEq]
  exact (show components M ↪ T from ⟨f, hinj⟩).encard_le

/-- Generic regular multiplier fibers bound every component of the
corresponding original equation slice. -/
theorem ae_equationSlice_components_encard_le_regularMultiplier_fiber {b r n : ℕ}
    (S : OpenSystem (b + r) n n) (hreg : S.RowRegular) :
    ∀ᵐ ell : Space (r + n) ∂volume, ∀ᵐ p : Space b ∂volume,
      (components (equationSlice b r S p)).encard ≤
        ((regularMultiplierSystem S (multiplierDirections b r n) ell).fiber p).encard := by
  filter_upwards [ae_regularMultiplierSystem_fiber_eq S hreg (multiplierDirections b r n)]
    with ell hell
  filter_upwards [hell] with p hp
  rw [hp]
  exact square_equationSlice_components_encard_le_multiplierSolutions S hreg p ell

/-- One generic tilt bounds every one-parameter fiber by its regular
multiplier fiber, for almost every retained parameter simultaneously. -/
theorem ae_square_fiber_encard_le_regularMultiplier_fiber {b n : ℕ}
    (S : OpenSystem (b + 1) n n) (hreg : S.RowRegular) :
    ∀ᵐ ell : Space (1 + n) ∂volume, ∀ᵐ p : Space b ∂volume, ∀ t : Space 1,
      (S.fiber (Fin.append p t)).encard ≤
        ((regularMultiplierSystem S (multiplierDirections b 1 n) ell).fiber p).encard := by
  filter_upwards [ae_equationSlice_components_encard_le_regularMultiplier_fiber S hreg]
    with ell hell
  filter_upwards [hell] with p hp
  intro t
  exact (square_fiber_encard_le_equationSlice_components S hreg p t).trans hp

/-- A uniform counting theorem with one fewer parameter gives a generic
uniform point bound for the original square system. -/
theorem exists_ae_square_fiber_bound_of_lower_parameter_bound {b n : ℕ}
    (S : OpenSystem (b + 1) n n) (hreg : S.RowRegular) (hS : S.AbsoluteZeroClosure)
    (hbound : ∀ (k : ℕ) (T : OpenSystem b k k), T.RowRegular →
      T.AbsoluteZeroClosure → T.UniformComponentBound) :
    ∃ N : ℕ, ∀ᵐ p : Space b ∂volume, ∀ t : Space 1,
      (S.fiber (Fin.append p t)).encard ≤ N := by
  obtain ⟨ell, hell⟩ := (ae_square_fiber_encard_le_regularMultiplier_fiber S hreg).exists
  let T := regularMultiplierSystem S (multiplierDirections b 1 n) ell
  have hTreg : T.RowRegular := regularMultiplierSystem_rowRegular S _ ell
  have hTzero : T.AbsoluteZeroClosure := regularMultiplierSystem_absoluteZeroClosure S _ ell hS
  obtain ⟨N, hN⟩ := (square_uniformComponentBound_iff T hTreg).mp (hbound _ T hTreg hTzero)
  refine ⟨N, ?_⟩
  filter_upwards [hell] with p hp
  exact fun t => (hp t).trans (hN p)

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.component_eq_connectedComponentIn_of_mem
#print axioms Hilbert16.ProjectionCount.retainedMultiplierCoordinates_append_slice
#print axioms Hilbert16.ProjectionCount.square_equationSlice_components_encard_le_multiplierSolutions
#print axioms Hilbert16.ProjectionCount.ae_equationSlice_components_encard_le_regularMultiplier_fiber
#print axioms Hilbert16.ProjectionCount.ae_square_fiber_encard_le_regularMultiplier_fiber
#print axioms Hilbert16.ProjectionCount.exists_ae_square_fiber_bound_of_lower_parameter_bound
