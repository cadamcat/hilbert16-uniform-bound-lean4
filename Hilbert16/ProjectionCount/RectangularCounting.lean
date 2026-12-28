import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.Barrier
import Hilbert16.ProjectionCount.BlockDerivative
import Hilbert16.ProjectionCount.ComponentMinima
import Hilbert16.ProjectionCount.ComponentMultipliers
import Hilbert16.ProjectionCount.FiberComponentCount
import Hilbert16.ProjectionCount.LagrangeMultipliers
import Hilbert16.ProjectionCount.MultiplierClosure
import Hilbert16.ProjectionCount.MultiplierComponentCount
import Hilbert16.ProjectionCount.MultiplierExpressions
import Hilbert16.ProjectionCount.MultiplierRegularity
import Hilbert16.ProjectionCount.MultiplierSystem
import Hilbert16.ProjectionCount.MultiplierTilts
import Hilbert16.ProjectionCount.RectangularTilts
import Hilbert16.ProjectionCount.SquareCounting
import Hilbert16.ProjectionCount.SquareFibers
import Hilbert16.ProjectionCount.SurjectiveLevelChart
/-!
# Uniform component counts for rectangular equation slices

Every component supplies a tilted-barrier multiplier solution. A common
regular tilt for a countable witness family reduces uniform component
counting to the square multiplier system.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem Set
open scoped ContDiff Topology

/-- Every component of a row-regular equation slice supplies a multiplier
solution for every prescribed tilt. -/
theorem equationSlice_component_multiplier {b r n m : ℕ}
    (S : OpenSystem (b + r) n m) (hreg : S.RowRegular) (p : Space b)
    (ell : Space (r + n)) {C : Set (Space (r + n))}
    (hC : C ∈ components (equationSlice b r S p)) :
    ∃ y ∈ C, ∃ lam : Space m,
      Fin.append (parameterSliceMap b r n p y) lam ∈
        (multiplierGenerated S (multiplierDirections b r n) ell).zeros := by
  let ι := parameterSliceMap b r n p
  let U : Set (Space (r + n)) := ι ⁻¹' S.domain
  let F : Space (r + n) → Space m := fun y => S.equation (ι y)
  let fullTilt := parameterSliceMap b r n 0 ell
  let φ : Space (r + n) → ℝ := fun y => tiltedBarrier S fullTilt (ι y)
  have hι : ContDiff ℝ ∞ ι := parameterSliceMap_contDiff p
  have hU : IsOpen U := S.domain_open.preimage hι.continuous
  have hF : ContDiffOn ℝ ∞ F U :=
    S.equation_analytic.contDiffOn_of_completeSpace.comp hι.contDiffOn (fun _ hy => hy)
  have hφ : ContDiffOn ℝ ∞ φ U :=
    (tiltedBarrier_analytic S fullTilt).contDiffOn_of_completeSpace.comp
      hι.contDiffOn (fun _ hy => hy)
  obtain ⟨y₀, hy₀, hCeq⟩ := hC
  obtain ⟨y, hy, hmin⟩ := tiltedBarrier_minimum_on_equation_slice_component S fullTilt ι
    (parameterSliceMap_isClosedEmbedding p) hy₀
  have hyC : y ∈ C := hCeq.symm ▸ hy
  have hySlice : y ∈ equationSlice b r S p :=
    connectedComponentIn_subset (equationSlice b r S p) y₀ hy
  have hminC : IsMinOn φ C y := hCeq.symm ▸ hmin
  have hC' : C ∈ components {w | w ∈ U ∧ F w = 0} := ⟨y₀, hy₀, hCeq⟩
  obtain ⟨⟨t, x⟩, hyx⟩ := (appendCoordinates r n).surjective y
  change Fin.append t x = y at hyx
  subst y
  have hroot : Fin.append t x ∈ U := hySlice.1
  have hzero : F (Fin.append t x) = 0 := hySlice.2
  have hblock : Function.Surjective (fderiv ℝ (fun v => F (Fin.append t v)) x) := by
    simpa only [F, ι, parameterSliceMap_append] using
      hreg.2 (Fin.append p t) x ((mem_equationSlice_append_iff S p t x).mp hySlice)
  have hfull : Function.Surjective (fderiv ℝ F (Fin.append t x)) :=
    full_derivative_surjective_of_unknown_block F t x
      ((hF.contDiffAt (hU.mem_nhds hroot)).differentiableAt (by simp)) hblock
  obtain ⟨lam, hlam⟩ := surjective_component_lagrange_multipliers hU F hF φ hφ
    (Fin.append t x) hroot hzero hfull hC' hyC hminC
  refine ⟨Fin.append t x, hyC, lam, ?_⟩
  rw [multiplierGenerated_zeros]
  refine ⟨?_, ?_⟩
  · rw [original_append]
    exact hySlice
  ext j
  rw [multiplierMap_apply S _ (by simpa only [original_append] using hySlice.1)]
  simp only [original_append, Fin.append_right]
  have hφderiv := fderiv_slice_tiltedBarrier_single S p ell (Fin.append t x) hySlice.1 j
  have heq (i : Fin m) := fderiv_parameterSlice_single p (fun w => S.equation w i)
    (Fin.append t x)
    ((analyticAt_pi_iff.mp (S.equation_analytic _ hySlice.1) i).differentiableAt) j
  have hgrad := hlam (Pi.single j 1)
  change fderiv ℝ φ (Fin.append t x) (Pi.single j 1) =
    ∑ i, lam i * fderiv ℝ (fun w => S.equation (ι w) i) (Fin.append t x) (Pi.single j 1) at hgrad
  rw [show fderiv ℝ φ (Fin.append t x) (Pi.single j 1) = _ from hφderiv] at hgrad
  simp only [ι, heq] at hgrad
  linarith

/-- Choosing one multiplier solution on each component embeds the components
of a rectangular equation slice into its unrestricted multiplier solutions. -/
theorem equationSlice_components_encard_le_multiplierSolutions {b r n m : ℕ}
    (S : OpenSystem (b + r) n m) (hreg : S.RowRegular) (p : Space b)
    (ell : Space (r + n)) :
    (components (equationSlice b r S p)).encard ≤
      ((fun u => retainedMultiplierCoordinates b r n m (p, u)) ⁻¹'
        (multiplierGenerated S (multiplierDirections b r n) ell).zeros).encard := by
  classical
  let M := equationSlice b r S p
  let T : Set (Space ((r + n) + m)) :=
    (fun u => retainedMultiplierCoordinates b r n m (p, u)) ⁻¹'
      (multiplierGenerated S (multiplierDirections b r n) ell).zeros
  have hex (C : components M) : ∃ y ∈ C.val, ∃ lam : Space m,
      Fin.append (parameterSliceMap b r n p y) lam ∈
        (multiplierGenerated S (multiplierDirections b r n) ell).zeros :=
    equationSlice_component_multiplier S hreg p ell C.property
  choose y hy using hex
  choose lam hsol using fun C => (hy C).2
  let f : components M → T := fun C =>
    ⟨Fin.append (y C) (lam C), by
      change retainedMultiplierCoordinates b r n m (p, Fin.append (y C) (lam C)) ∈
        (multiplierGenerated S (multiplierDirections b r n) ell).zeros
      rw [retainedMultiplierCoordinates_append_slice]
      exact hsol C⟩
  have hinj : Function.Injective f := by
    intro C D hCD
    have happ := congrArg Subtype.val hCD
    change Fin.append (y C) (lam C) = Fin.append (y D) (lam D) at happ
    have hyEq : y C = y D := by
      ext j
      simpa using congrFun happ (Fin.castAdd m j)
    apply Subtype.ext
    rw [component_eq_connectedComponentIn_of_mem C.property (hy C).1,
      component_eq_connectedComponentIn_of_mem D.property (hy D).1, hyEq]
  exact (show components M ↪ T from ⟨f, hinj⟩).encard_le

/-- Absolute zero closure gives a uniform finite component bound for all
retained-parameter slices of a row-regular rectangular system. -/
theorem equationSlice_uniformComponentBound {b r n m : ℕ}
    (S : OpenSystem (b + r) n m) (hreg : S.RowRegular) (hS : S.AbsoluteZeroClosure) :
    ∃ N : ℕ, ∀ p : Space b, (components (equationSlice b r S p)).encard ≤ N := by
  classical
  by_contra! h
  choose p hp using h
  obtain ⟨ell, hell⟩ := exists_rectangular_regularMultiplierSystem_fiber_eq_on_countable
    S hreg (multiplierDirections b r n) p
  let T := regularMultiplierSystem S (multiplierDirections b r n) ell
  have hTreg : T.RowRegular := regularMultiplierSystem_rowRegular S _ ell
  have hTzero : T.AbsoluteZeroClosure := regularMultiplierSystem_absoluteZeroClosure S _ ell hS
  obtain ⟨N, hN⟩ := (square_uniformComponentBound_iff T hTreg).mp
    (square_uniformComponentBound T hTreg hTzero)
  have hle := equationSlice_components_encard_le_multiplierSolutions S hreg (p N) ell
  rw [← hell N] at hle
  exact (not_le_of_gt (hp N)) (hle.trans (hN (p N)))

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.equationSlice_component_multiplier
#print axioms Hilbert16.ProjectionCount.equationSlice_components_encard_le_multiplierSolutions
#print axioms Hilbert16.ProjectionCount.equationSlice_uniformComponentBound
