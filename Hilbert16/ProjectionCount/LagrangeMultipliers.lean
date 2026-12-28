import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.BlockDerivative
import Hilbert16.ProjectionCount.LocalComponentMinima
/-!
# Normalized Lagrange multipliers on regular components

At a regular constrained minimum the objective differential is a linear
combination of the equation differentials. Surjectivity rules out an abnormal
multiplier, and finite coordinates express the normalized functional explicitly.
-/

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Set
open scoped ContDiff BigOperators Topology

/-- Surjectivity of the constraint differential permits normalization of the
multiplier of the objective to one. -/
theorem exists_normalized_lagrange_multiplier
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {G : E → F} {φ : E → ℝ} {z : E} {A : E →L[ℝ] F} {B : E →L[ℝ] ℝ}
    (hmin : IsLocalMinOn φ {w | G w = G z} z)
    (hG : HasStrictFDerivAt G A z) (hφ : HasStrictFDerivAt φ B z)
    (hA : Function.Surjective A) :
    ∃ Λ : Module.Dual ℝ F, ∀ v, B v = Λ (A v) := by
  have hext : IsLocalExtrOn φ {w | G w = G z} z := Or.inl hmin
  obtain ⟨Λ, c, hnonzero, hrelation⟩ :=
    hext.exists_linear_map_of_hasStrictFDerivAt hG hφ
  have hc : c ≠ 0 := by
    intro hc
    have hΛ : Λ = 0 := by
      ext w
      obtain ⟨v, hv⟩ := hA w
      simpa [hc, hv] using hrelation v
    exact hnonzero (by simp [hΛ, hc])
  refine ⟨(-c)⁻¹ • Λ, fun v => ?_⟩
  change B v = (-c)⁻¹ * Λ (A v)
  apply (eq_inv_mul_iff_mul_eq₀ (neg_ne_zero.mpr hc)).2
  have h := hrelation v
  simp only [smul_eq_mul] at h
  linarith

/-- The coefficients of a functional are its values on coordinate unit vectors. -/
theorem dual_apply_eq_coordinate_sum {n : ℕ} (Λ : Module.Dual ℝ (Space n))
    (v : Space n) : Λ v = ∑ j, Λ (Pi.single j 1) * v j := by
  classical
  calc
    Λ v = Λ (∑ j, Pi.single j (v j)) :=
      congrArg Λ (Finset.univ_sum_single v).symm
    _ = ∑ j, Λ (Pi.single j (v j)) := map_sum Λ _ _
    _ = ∑ j, Λ (Pi.single j 1) * v j := by
      apply Finset.sum_congr rfl
      intro j _
      have hsingle : Pi.single j (v j) = v j • (Pi.single j 1 : Space n) := by
        simpa using Pi.single_smul' j (v j) (1 : ℝ)
      rw [hsingle, map_smul]
      simp [smul_eq_mul, mul_comm]

/-- Surjectivity in an unknown coordinate block implies surjectivity of the
full derivative, also for rectangular constraint maps. -/
theorem full_derivative_surjective_of_unknown_block {r n m : ℕ}
    (F : Space (r + n) → Space m) (q : Space r) (x : Space n)
    (hF : DifferentiableAt ℝ F (Fin.append q x))
    (hblock : Function.Surjective (fderiv ℝ (fun y => F (Fin.append q y)) x)) :
    Function.Surjective (fderiv ℝ F (Fin.append q x)) := by
  let J : Space n →L[ℝ] Space (r + n) :=
    (appendCoordinates r n).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)
  have hJ : HasFDerivAt (fun y => Fin.append q y) J x :=
    (appendCoordinates r n).hasFDerivAt.comp x (hasFDerivAt_prodMk_right q x)
  have hchain := hF.hasFDerivAt.comp x hJ
  have hderiv : fderiv ℝ (fun y => F (Fin.append q y)) x =
      (fderiv ℝ F (Fin.append q x)).comp J := by
    simpa only [Function.comp_def] using hchain.fderiv
  rw [hderiv] at hblock
  intro w
  obtain ⟨v, hv⟩ := hblock w
  exact ⟨J v, hv⟩

/-- Smooth regular constraints have coordinate multipliers at a local minimum.
The identity holds in every direction, including coordinate unit vectors. -/
theorem exists_coordinate_lagrange_multipliers
    {d m : ℕ} {U : Set (Space d)} (hU : IsOpen U)
    (F : Space d → Space m) (hF : ContDiffOn ℝ ∞ F U)
    (φ : Space d → ℝ) (hφ : ContDiffOn ℝ ∞ φ U)
    (z : Space d) (hz : z ∈ U) (hzero : F z = 0)
    (hreg : Function.Surjective (fderiv ℝ F z))
    (hmin : IsLocalMinOn φ {w | F w = 0} z) :
    ∃ lam : Space m, ∀ v : Space d,
      fderiv ℝ φ z v = ∑ i, lam i * fderiv ℝ (fun w => F w i) z v := by
  have hFAt := hF.contDiffAt (hU.mem_nhds hz)
  have hφAt := hφ.contDiffAt (hU.mem_nhds hz)
  have hmin' : IsLocalMinOn φ {w | F w = F z} z := by
    simpa only [hzero] using hmin
  obtain ⟨Λ, hΛ⟩ := exists_normalized_lagrange_multiplier hmin'
    (hFAt.hasStrictFDerivAt (by simp)) (hφAt.hasStrictFDerivAt (by simp)) hreg
  refine ⟨fun i => Λ (Pi.single i 1), fun v => ?_⟩
  have h := (hΛ v).trans (dual_apply_eq_coordinate_sum Λ _)
  simpa only [fderiv_apply (hFAt.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using h

/-- A smooth objective minimized on a regular equation component satisfies
the normalized multiplier equations at that minimum. -/
theorem regular_component_lagrange_multipliers
    {r n : ℕ} {U : Set (Space (r + n))} (hU : IsOpen U)
    (F : Space (r + n) → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (q : Space r) (x : Space n)
    (hroot : Fin.append q x ∈ U) (hzero : F (Fin.append q x) = 0)
    (hreg : Function.Bijective (fderiv ℝ (fun y => F (Fin.append q y)) x))
    (φ : Space (r + n) → ℝ) (hφ : ContDiffOn ℝ ∞ φ U)
    {C : Set (Space (r + n))} (hC : C ∈ components {z | z ∈ U ∧ F z = 0})
    (hxC : Fin.append q x ∈ C) (hmin : IsMinOn φ C (Fin.append q x)) :
    ∃ lam : Space n, ∀ v : Space (r + n),
      fderiv ℝ φ (Fin.append q x) v =
        ∑ i, lam i * fderiv ℝ (fun w => F w i) (Fin.append q x) v := by
  have hsurj := full_derivative_surjective_of_unknown_block F q x
    ((hF.contDiffAt (hU.mem_nhds hroot)).differentiableAt (by simp)) hreg.2
  exact exists_coordinate_lagrange_multipliers hU F hF φ hφ (Fin.append q x) hroot hzero
    hsurj (regular_zero_component_minimum_isLocalMinOn hU F hF q x hroot hzero hreg
      φ hC hxC hmin)

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.exists_normalized_lagrange_multiplier
#print axioms Hilbert16.ProjectionCount.dual_apply_eq_coordinate_sum
#print axioms Hilbert16.ProjectionCount.full_derivative_surjective_of_unknown_block
#print axioms Hilbert16.ProjectionCount.exists_coordinate_lagrange_multipliers
#print axioms Hilbert16.ProjectionCount.regular_component_lagrange_multipliers
