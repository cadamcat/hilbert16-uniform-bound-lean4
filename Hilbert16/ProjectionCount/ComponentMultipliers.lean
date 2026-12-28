import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.Barrier
import Hilbert16.ProjectionCount.BlockDerivative
import Hilbert16.ProjectionCount.ComponentMinima
import Hilbert16.ProjectionCount.FiberComponentCount
import Hilbert16.ProjectionCount.LagrangeMultipliers
import Hilbert16.ProjectionCount.MultiplierExpressions
import Hilbert16.ProjectionCount.MultiplierTilts
import Hilbert16.ProjectionCount.RetainedProjection
/-!
# Multiplier solutions on equation components

Every component of a regular square equation slice contains a minimum of a
fixed tilted barrier. Its constrained derivative gives a solution of the
retained multiplier equations with exactly that tilt.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem Set Topology
open scoped ContDiff

/-- The linear part of a slice that fixes the first parameter block. -/
def parameterSliceLinearMap (b r n : ℕ) : Space (r + n) →L[ℝ] Space ((b + r) + n) :=
  (regroupCoordinates b r n).toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Space b) (Space (r + n)))

theorem parameterSliceMap_hasFDerivAt {b r n : ℕ} (p : Space b) (y : Space (r + n)) :
    HasFDerivAt (parameterSliceMap b r n p) (parameterSliceLinearMap b r n) y :=
  (regroupCoordinates b r n).hasFDerivAt.comp y (hasFDerivAt_prodMk_right p y)

/-- Fixing some parameters is a closed embedding in the original coordinates. -/
theorem parameterSliceMap_isClosedEmbedding {b r n : ℕ} (p : Space b) :
    IsClosedEmbedding (parameterSliceMap b r n p) := by
  have h := (appendCoordinates b (r + n)).symm.toHomeomorph.isClosedEmbedding.comp
    (append_isClosedEmbedding (n := r + n) p)
  have heq : (fun y : Space (r + n) =>
      (appendCoordinates b (r + n)).symm (Fin.append p y)) = fun y => (p, y) := by
    funext y
    exact (appendCoordinates b (r + n)).symm_apply_apply (p, y)
  change IsClosedEmbedding (fun y => (appendCoordinates b (r + n)).symm (Fin.append p y)) at h
  rw [heq] at h
  exact (regroupCoordinates b r n).toHomeomorph.isClosedEmbedding.comp h

/-- Varying coordinates retain their values under the slice embedding. -/
theorem parameterSliceMap_direction {b r n : ℕ} (p : Space b) (y : Space (r + n))
    (j : Fin (r + n)) :
    parameterSliceMap b r n p y (multiplierDirections b r n j) = y j := by
  obtain ⟨⟨t, x⟩, hy⟩ := (appendCoordinates r n).surjective y
  change Fin.append t x = y at hy
  subst y
  rw [parameterSliceMap_append]
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp [multiplierDirections]
  · intro i
    simp [multiplierDirections]

/-- A slice coordinate unit vector is the corresponding original coordinate
unit vector, with zero entries on all fixed parameters. -/
theorem parameterSliceLinearMap_single {b r n : ℕ} (j : Fin (r + n)) :
    parameterSliceLinearMap b r n (Pi.single j 1) =
      Pi.single (multiplierDirections b r n j) 1 := by
  have hcross {u v : ℕ} (i : Fin u) (k : Fin v) :
      Fin.castAdd v i ≠ Fin.natAdd u k := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  have hcross' {u v : ℕ} (i : Fin u) (k : Fin v) :
      Fin.natAdd u k ≠ Fin.castAdd v i := (hcross i k).symm
  change parameterSliceMap b r n 0 (Pi.single j 1) = _
  refine Fin.addCases ?_ ?_ j
  · intro j
    have hs : (Pi.single (Fin.castAdd n j) 1 : Space (r + n)) =
        Fin.append (Pi.single j 1) 0 := by
      ext k
      refine Fin.addCases ?_ ?_ k <;> intro i <;> simp [Pi.single_apply, hcross, hcross']
    rw [hs, parameterSliceMap_append]
    ext k
    refine Fin.addCases ?_ ?_ k
    · intro k
      refine Fin.addCases ?_ ?_ k <;> intro i <;>
        simp [multiplierDirections, Pi.single_apply, hcross, hcross']
    · intro i
      simp [multiplierDirections, Pi.single_apply, hcross, hcross']
  · intro j
    have hs : (Pi.single (Fin.natAdd r j) 1 : Space (r + n)) =
        Fin.append 0 (Pi.single j 1) := by
      ext k
      refine Fin.addCases ?_ ?_ k <;> intro i <;> simp [Pi.single_apply, hcross, hcross']
    rw [hs, parameterSliceMap_append]
    ext k
    refine Fin.addCases ?_ ?_ k
    · intro k
      refine Fin.addCases ?_ ?_ k <;> intro i <;>
        simp [multiplierDirections, Pi.single_apply, hcross, hcross']
    · intro i
      simp [multiplierDirections, Pi.single_apply, hcross, hcross']

/-- Restriction to a slice preserves differentiation in each varying original
coordinate. -/
theorem fderiv_parameterSlice_single {b r n : ℕ} (p : Space b)
    (f : Space ((b + r) + n) → ℝ) (y : Space (r + n))
    (hf : DifferentiableAt ℝ f (parameterSliceMap b r n p y)) (j : Fin (r + n)) :
    fderiv ℝ (fun w => f (parameterSliceMap b r n p w)) y (Pi.single j 1) =
      fderiv ℝ f (parameterSliceMap b r n p y)
        (Pi.single (multiplierDirections b r n j) 1) := by
  change fderiv ℝ (f ∘ parameterSliceMap b r n p) y (Pi.single j 1) = _
  rw [(hf.hasFDerivAt.comp y (parameterSliceMap_hasFDerivAt p y)).fderiv,
    ContinuousLinearMap.comp_apply, parameterSliceLinearMap_single]

/-- The continuous linear functional with the specified coordinate coefficients. -/
def coordinateTilt {d : ℕ} (ell : Space d) : Space d →L[ℝ] ℝ :=
  ∑ j, ell j • ContinuousLinearMap.proj (R := ℝ) j

theorem coordinateTilt_apply {d : ℕ} (ell z : Space d) :
    coordinateTilt ell z = ∑ j, ell j * z j := by
  simp [coordinateTilt]

theorem coordinateTilt_single {d : ℕ} (ell : Space d) (j : Fin d) :
    coordinateTilt ell (Pi.single j 1) = ell j := by
  classical
  simp [coordinateTilt_apply, Pi.single_apply]

/-- A fixed linear tilt adds its coefficient to each coordinate derivative. -/
theorem fderiv_tiltedBarrier_single {a n m : ℕ} (S : OpenSystem a n m)
    (ell z : Space (a + n)) (hz : z ∈ S.domain) (j : Fin (a + n)) :
    fderiv ℝ (tiltedBarrier S ell) z (Pi.single j 1) =
      fderiv ℝ (barrier S) z (Pi.single j 1) + ell j := by
  have h := (barrier_analytic S z hz).differentiableAt.hasFDerivAt.add
    (coordinateTilt ell).hasFDerivAt
  change HasFDerivAt (fun w => barrier S w + coordinateTilt ell w) _ z at h
  have heq : (fun w => barrier S w + coordinateTilt ell w) = tiltedBarrier S ell := by
    funext w
    rw [coordinateTilt_apply]
    rfl
  rw [heq] at h
  rw [h.fderiv, ContinuousLinearMap.add_apply, coordinateTilt_single]

/-- Extending the tilt by zero on retained parameters gives the exact slice
tilt coefficients in the multiplier equations. -/
theorem fderiv_slice_tiltedBarrier_single {b r n m : ℕ} (S : OpenSystem (b + r) n m)
    (p : Space b) (ell y : Space (r + n))
    (hy : parameterSliceMap b r n p y ∈ S.domain) (j : Fin (r + n)) :
    fderiv ℝ (fun w => tiltedBarrier S (parameterSliceMap b r n 0 ell)
      (parameterSliceMap b r n p w)) y (Pi.single j 1) =
        fderiv ℝ (barrier S) (parameterSliceMap b r n p y)
          (Pi.single (multiplierDirections b r n j) 1) + ell j := by
  rw [fderiv_parameterSlice_single p _ y
    ((tiltedBarrier_analytic S _ _ hy).differentiableAt) j,
    fderiv_tiltedBarrier_single S _ _ hy, parameterSliceMap_direction]

/-- Every component of a square regular equation slice supplies a solution
of the generated multiplier equations for every fixed tilt. -/
theorem square_equationSlice_component_multiplier {b r n : ℕ}
    (S : OpenSystem (b + r) n n) (hreg : S.RowRegular) (p : Space b)
    (ell : Space (r + n)) {C : Set (Space (r + n))}
    (hC : C ∈ components (equationSlice b r S p)) :
    ∃ y ∈ C, ∃ lam : Space n,
      Fin.append (parameterSliceMap b r n p y) lam ∈
        (multiplierGenerated S (multiplierDirections b r n) ell).zeros := by
  let ι := parameterSliceMap b r n p
  let U : Set (Space (r + n)) := ι ⁻¹' S.domain
  let F : Space (r + n) → Space n := fun y => S.equation (ι y)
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
  obtain ⟨lam, hlam⟩ := regular_component_lagrange_multipliers hU F hF t x hroot hzero
    (square_equationSlice_regular S hreg p t x hySlice) φ hφ hC' hyC hminC
  refine ⟨Fin.append t x, hyC, lam, ?_⟩
  rw [multiplierGenerated_zeros]
  refine ⟨?_, ?_⟩
  · rw [original_append]
    exact hySlice
  ext j
  rw [multiplierMap_apply S _ (by simpa only [original_append] using hySlice.1)]
  simp only [original_append, Fin.append_right]
  have hφderiv := fderiv_slice_tiltedBarrier_single S p ell (Fin.append t x) hySlice.1 j
  have heq (i : Fin n) := fderiv_parameterSlice_single p (fun w => S.equation w i)
    (Fin.append t x)
    ((analyticAt_pi_iff.mp (S.equation_analytic _ hySlice.1) i).differentiableAt) j
  have hgrad := hlam (Pi.single j 1)
  change fderiv ℝ φ (Fin.append t x) (Pi.single j 1) =
    ∑ i, lam i * fderiv ℝ (fun w => S.equation (ι w) i) (Fin.append t x) (Pi.single j 1) at hgrad
  rw [show fderiv ℝ φ (Fin.append t x) (Pi.single j 1) = _ from hφderiv] at hgrad
  simp only [ι, heq] at hgrad
  linarith

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.parameterSliceMap_isClosedEmbedding
#print axioms Hilbert16.ProjectionCount.parameterSliceLinearMap_single
#print axioms Hilbert16.ProjectionCount.fderiv_parameterSlice_single
#print axioms Hilbert16.ProjectionCount.fderiv_slice_tiltedBarrier_single
#print axioms Hilbert16.ProjectionCount.square_equationSlice_component_multiplier
