import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.BlockDerivative
import Hilbert16.ProjectionCount.ChartCriticalValues
import Hilbert16.ProjectionCount.CountableCharts
import Hilbert16.ProjectionCount.ZeroLevelChart
/-!
# Jacobians of projections on regular levels

The derivative of a projected zero-level chart is invertible exactly when the
combined equation and projection map has invertible derivative. Consequently
the critical values can be specified by the combined Jacobian.
-/

namespace Hilbert16.ProjectionCount

open scoped ContDiff Topology
open Hilbert16.Blueprint MeasureTheory

/-- A splitting of a surjective equation map identifies its kernel with the
parameter space, and detects invertibility of any complementary projection. -/
theorem bijective_equations_projection_iff
    {E P Q : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]
    (R : E →ₗ[ℝ] P) (A : E →ₗ[ℝ] Q) (B : E →ₗ[ℝ] P) (D : P →ₗ[ℝ] E)
    (hRA : Function.Bijective (R.prod A))
    (hRD : R.comp D = LinearMap.id) (hAD : A.comp D = 0) :
    Function.Bijective (A.prod B) ↔ Function.Bijective (B.comp D) := by
  have hRD' (p : P) : R (D p) = p := DFunLike.congr_fun hRD p
  have hAD' (p : P) : A (D p) = 0 := DFunLike.congr_fun hAD p
  have hkernel (v : E) (hv : A v = 0) : D (R v) = v := by
    apply hRA.1
    apply Prod.ext
    · exact hRD' (R v)
    · exact (hAD' (R v)).trans hv.symm
  constructor
  · intro h
    constructor
    · intro p p' hpp'
      have hD : D p = D p' := h.1 (by
        apply Prod.ext
        · exact (hAD' p).trans (hAD' p').symm
        · exact hpp')
      calc
        p = R (D p) := (hRD' p).symm
        _ = R (D p') := congrArg R hD
        _ = p' := hRD' p'
    · intro b
      obtain ⟨v, hv⟩ := h.2 (0, b)
      have hvA : A v = 0 := congrArg Prod.fst hv
      refine ⟨R v, ?_⟩
      change B (D (R v)) = b
      rw [hkernel v hvA]
      exact congrArg Prod.snd hv
  · intro h
    constructor
    · intro v w hvw
      have hA : A (v - w) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr (congrArg Prod.fst hvw)
      have hB : B (v - w) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr (congrArg Prod.snd hvw)
      have hR : R (v - w) = 0 := h.1 (by
        change B (D (R (v - w))) = B (D 0)
        simpa only [hkernel (v - w) hA, map_zero] using hB)
      apply sub_eq_zero.mp
      calc
        v - w = D (R (v - w)) := (hkernel (v - w) hA).symm
        _ = 0 := by rw [hR, map_zero]
    · rintro ⟨a, b⟩
      obtain ⟨v, hv⟩ := hRA.2 (0, a)
      obtain ⟨p, hp⟩ := h.2 (b - B v)
      refine ⟨v + D p, Prod.ext ?_ ?_⟩
      · change A (v + D p) = a
        rw [map_add, hAD', add_zero]
        exact congrArg Prod.snd hv
      · change B (v + D p) = b
        rw [map_add]
        change B v + (B.comp D) p = b
        rw [hp]
        abel

/-- The combined equation and projection Jacobian is invertible exactly when
the projection expressed in a local zero-level chart has invertible derivative. -/
theorem ZeroLevelChart.combined_derivative_bijective_iff {r n : ℕ}
    {U : Set (Space (r + n))} {F : Space (r + n) → Space n}
    (C : ZeroLevelChart F U) (P : Space (r + n) → Space r)
    (q : Space r) (hq : q ∈ C.base)
    (hF : DifferentiableAt ℝ F (C.parametrize q))
    (hP : DifferentiableAt ℝ P (C.parametrize q))
    (hreg : Function.Bijective
      (fderiv ℝ (augmentedEquationMap F) (C.parametrize q))) :
    Function.Bijective (fderiv ℝ (fun z => (F z, P z)) (C.parametrize q)) ↔
      Function.Bijective (fderiv ℝ (P ∘ C.parametrize) q) := by
  let z := C.parametrize q
  let R := fderiv ℝ (parameterCoordinates (r := r) (n := n)) z
  let A := fderiv ℝ F z
  let B := fderiv ℝ P z
  let D := fderiv ℝ C.parametrize q
  have hψ : DifferentiableAt ℝ C.parametrize q :=
    (C.smooth.contDiffAt (C.base_open.mem_nhds hq)).differentiableAt (by simp)
  have hprefix : DifferentiableAt ℝ (parameterCoordinates (r := r) (n := n)) z := by
    fun_prop [parameterCoordinates]
  have hprefixEq : parameterCoordinates ∘ C.parametrize =ᶠ[𝓝 q] id := by
    filter_upwards [C.base_open.mem_nhds hq] with p hp
    exact (C.map_base p hp).2.1
  have hzeroEq : F ∘ C.parametrize =ᶠ[𝓝 q] (fun _ => (0 : Space n)) := by
    filter_upwards [C.base_open.mem_nhds hq] with p hp
    exact (C.map_base p hp).2.2
  have hRD : R.comp D = ContinuousLinearMap.id ℝ (Space r) :=
    (hprefix.hasFDerivAt.comp q hψ.hasFDerivAt).unique
      ((hasFDerivAt_id q).congr_of_eventuallyEq hprefixEq)
  have hAD : A.comp D = 0 :=
    (hF.hasFDerivAt.comp q hψ.hasFDerivAt).unique
      ((hasFDerivAt_const (0 : Space n) q).congr_of_eventuallyEq hzeroEq)
  have haug : fderiv ℝ (augmentedEquationMap F) z = R.prod A :=
    (hprefix.hasFDerivAt.prodMk hF.hasFDerivAt).fderiv
  have hRA : Function.Bijective (R.prod A) := by
    rwa [haug] at hreg
  have hfull : fderiv ℝ (fun y => (F y, P y)) z = A.prod B :=
    (hF.hasFDerivAt.prodMk hP.hasFDerivAt).fderiv
  have hproj : fderiv ℝ (P ∘ C.parametrize) q = B.comp D :=
    (hP.hasFDerivAt.comp q hψ.hasFDerivAt).fderiv
  rw [hfull, hproj]
  exact bijective_equations_projection_iff R.toLinearMap A.toLinearMap
    B.toLinearMap D.toLinearMap hRA
    (congrArg ContinuousLinearMap.toLinearMap hRD)
    (congrArg ContinuousLinearMap.toLinearMap hAD)

/-- On a regular square equation level, the image of points with singular
combined equation and projection Jacobian has measure zero. -/
theorem regular_level_critical_values_null {r n : ℕ} {U : Set (Space (r + n))}
    (hU : IsOpen U) (F : Space (r + n) → Space n)
    (hF : ContDiffOn ℝ ∞ F U)
    (hreg : ∀ (q : Space r) (x : Space n), Fin.append q x ∈ U →
      F (Fin.append q x) = 0 →
      Function.Surjective (fderiv ℝ (fun y => F (Fin.append q y)) x))
    (P : Space (r + n) → Space r) (hP : ContDiffOn ℝ ∞ P U)
    (s : Set (Space (r + n))) (hs : ∀ z ∈ s, z ∈ U ∧ F z = 0)
    (hsing : ∀ z ∈ s,
      ¬ Function.Bijective (fderiv ℝ (fun y => (F y, P y)) z)) :
    volume (P '' s) = 0 := by
  apply zero_level_critical_values_null hU F hF hreg P hP s hs
  intro C q hq hqs hsurj
  let z := C.parametrize q
  have hzU : z ∈ U := C.source_subset (C.map_base q hq).1
  have hzF : F z = 0 := (C.map_base q hq).2.2
  have hFAt : DifferentiableAt ℝ F z :=
    (hF.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  have hPAt : DifferentiableAt ℝ P z :=
    (hP.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  let q₀ : Space r := parameterCoordinates z
  let x₀ : Space n := fun i => z (Fin.natAdd r i)
  have hsplit : Fin.append q₀ x₀ = z := Fin.append_castAdd_natAdd
  have hroot : Fin.append q₀ x₀ ∈ U := by rwa [hsplit]
  have hzero : F (Fin.append q₀ x₀) = 0 := by rwa [hsplit]
  have hunknown := hreg q₀ x₀ hroot hzero
  have hunknownBij : Function.Bijective
      (fderiv ℝ (fun x => F (Fin.append q₀ x)) x₀) :=
    ⟨LinearMap.injective_iff_surjective.mpr hunknown, hunknown⟩
  have haugreg : Function.Bijective (fderiv ℝ (augmentedEquationMap F) z) := by
    have hFAt' : DifferentiableAt ℝ F (Fin.append q₀ x₀) := by rwa [hsplit]
    have h := (augmented_derivative_bijective_iff F q₀ x₀ hFAt').mpr hunknownBij
    rwa [hsplit] at h
  have hchartBij : Function.Bijective (fderiv ℝ (P ∘ C.parametrize) q) :=
    ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  exact hsing z hqs
    ((C.combined_derivative_bijective_iff P q hq hFAt hPAt haugreg).mpr hchartBij)

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.bijective_equations_projection_iff
#print axioms Hilbert16.ProjectionCount.ZeroLevelChart.combined_derivative_bijective_iff
#print axioms Hilbert16.ProjectionCount.regular_level_critical_values_null
