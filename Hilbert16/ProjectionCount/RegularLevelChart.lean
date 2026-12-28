import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.BlockDerivative
import Hilbert16.ProjectionCount.LocalInverse
import Hilbert16.ProjectionCount.ZeroLevelChart
/-!
# Local graphs at regular zeros

Invertibility of the unknown-variable derivative at one zero gives a smooth
local graph that parametrizes all zeros in an ambient open neighborhood.
-/

namespace Hilbert16.ProjectionCount

open scoped ContDiff Topology
open Hilbert16.Blueprint

/-- Invertibility at a single point suffices for a smooth local inverse with
source contained in the prescribed open domain. -/
theorem exists_smooth_local_equiv_at
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} (hU : IsOpen U) (f : E → F) (hf : ContDiffOn ℝ ∞ f U)
    (x : E) (hx : x ∈ U) (hreg : Function.Bijective (fderiv ℝ f x)) :
    ∃ e : OpenPartialHomeomorph E F,
      x ∈ e.source ∧ e.source ⊆ U ∧ (e : E → F) = f ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  let W : Set E := U ∩ {z | (fderiv ℝ f z).IsInvertible}
  have hcont : ContinuousOn (fun z => fderiv ℝ f z) U :=
    hf.continuousOn_fderiv_of_isOpen hU (by simp)
  have hW : IsOpen W :=
    hcont.isOpen_inter_preimage hU ContinuousLinearMap.isOpen_setOfPred_isInvertible
  let D := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
    (LinearMap.ker_eq_bot.mpr hreg.1) (LinearMap.range_eq_top.mpr hreg.2)
  have hxW : x ∈ W := ⟨hx, D, rfl⟩
  have hWU : W ⊆ U := Set.inter_subset_left
  have hregW : ∀ z ∈ W, Function.Bijective (fderiv ℝ f z) :=
    fun z hz => hz.2.bijective
  obtain ⟨e, hxe, heW, hef, hesmooth⟩ :=
    exists_smooth_local_equiv_on hW f (hf.mono hWU) hregW x hxW
  exact ⟨e, hxe, heW.trans hWU, hef, hesmooth⟩

/-- A regular zero has a smooth local graph covering every zero in a smaller
ambient open set. Projection to the parameter block is inverse to the graph. -/
theorem exists_regular_zero_level_chart {r n : ℕ} {U : Set (Space (r + n))}
    (hU : IsOpen U) (F : Space (r + n) → Space n)
    (hF : ContDiffOn ℝ ∞ F U) (q₀ : Space r) (x₀ : Space n)
    (hroot : Fin.append q₀ x₀ ∈ U) (hzero : F (Fin.append q₀ x₀) = 0)
    (hreg : Function.Bijective (fderiv ℝ (fun x => F (Fin.append q₀ x)) x₀)) :
    ∃ (W : Set (Space (r + n))) (V : Set (Space r))
        (ψ : Space r → Space (r + n)),
      IsOpen W ∧ Fin.append q₀ x₀ ∈ W ∧ W ⊆ U ∧
      IsOpen V ∧ q₀ ∈ V ∧ ContDiffOn ℝ ∞ ψ V ∧ ψ q₀ = Fin.append q₀ x₀ ∧
      (∀ q ∈ V, ψ q ∈ W ∧ parameterCoordinates (ψ q) = q ∧ F (ψ q) = 0) ∧
      ∀ z ∈ W, F z = 0 →
        parameterCoordinates z ∈ V ∧ ψ (parameterCoordinates z) = z := by
  have hprefix : ContDiffOn ℝ ∞ (parameterCoordinates (r := r) (n := n)) U := by
    fun_prop [parameterCoordinates]
  have haug : ContDiffOn ℝ ∞ (augmentedEquationMap F) U := hprefix.prodMk hF
  have hFAt : DifferentiableAt ℝ F (Fin.append q₀ x₀) :=
    (hF.contDiffAt (hU.mem_nhds hroot)).differentiableAt (by simp)
  have haugreg : Function.Bijective
      (fderiv ℝ (augmentedEquationMap F) (Fin.append q₀ x₀)) :=
    (augmented_derivative_bijective_iff F q₀ x₀ hFAt).mpr hreg
  obtain ⟨e, heSource, heSourceU, heFun, heSmooth⟩ :=
    exists_smooth_local_equiv_at hU (augmentedEquationMap F) haug
      (Fin.append q₀ x₀) hroot haugreg
  let zeroSection : Space r → Space r × Space n := fun q => (q, 0)
  let V : Set (Space r) := zeroSection ⁻¹' e.target
  let ψ : Space r → Space (r + n) := fun q => e.symm (zeroSection q)
  have hV : IsOpen V :=
    e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hsection : ContDiffOn ℝ ∞ zeroSection V := by fun_prop
  have hψ : ContDiffOn ℝ ∞ ψ V :=
    heSmooth.comp hsection (fun q hq => hq)
  have hmapzero (z : Space (r + n)) (hz : F z = 0) :
      e z = zeroSection (parameterCoordinates z) := by
    rw [heFun]
    exact Prod.ext rfl hz
  have hcover : ∀ z ∈ e.source, F z = 0 →
      parameterCoordinates z ∈ V ∧ ψ (parameterCoordinates z) = z := by
    intro z hz hzF
    have hzmap := hmapzero z hzF
    constructor
    · change zeroSection (parameterCoordinates z) ∈ e.target
      rw [← hzmap]
      exact e.map_source hz
    · change e.symm (zeroSection (parameterCoordinates z)) = z
      rw [← hzmap]
      exact e.left_inv hz
  have hprefix₀ : parameterCoordinates (Fin.append q₀ x₀) = q₀ := by
    ext i
    simp [parameterCoordinates]
  have hq₀ : q₀ ∈ V := by
    simpa [hprefix₀] using (hcover (Fin.append q₀ x₀) heSource hzero).1
  have hψ₀ : ψ q₀ = Fin.append q₀ x₀ := by
    simpa [hprefix₀] using (hcover (Fin.append q₀ x₀) heSource hzero).2
  refine ⟨e.source, V, ψ, e.open_source, heSource, heSourceU, hV, hq₀,
    hψ, hψ₀, ?_, hcover⟩
  intro q hq
  have hsource : ψ q ∈ e.source := e.map_target hq
  have hmap : augmentedEquationMap F (ψ q) = zeroSection q := by
    have heq := e.right_inv hq
    rw [heFun] at heq
    exact heq
  exact ⟨hsource, congrArg Prod.fst hmap, congrArg Prod.snd hmap⟩

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.exists_smooth_local_equiv_at
#print axioms Hilbert16.ProjectionCount.exists_regular_zero_level_chart
