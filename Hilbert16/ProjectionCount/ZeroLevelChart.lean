import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.LocalInverse
/-!
# Smooth charts for regular equation levels

A regular square equation block gives a smooth local graph over the remaining
coordinates.
-/

namespace Hilbert16.ProjectionCount

open scoped ContDiff Topology
open Hilbert16.Blueprint

/-- The parameter coordinates of a point in a product coordinate space. -/
def parameterCoordinates {r n : ℕ} (z : Space (r + n)) : Space r :=
  fun i => z (Fin.castAdd n i)

/-- Add the parameter coordinates to a square equation map. -/
def augmentedEquationMap {r n : ℕ} (F : Space (r + n) → Space n)
    (z : Space (r + n)) : Space r × Space n :=
  (parameterCoordinates z, F z)

/-- A smooth square equation map with bijective augmented derivative has a
smooth local zero graph over its parameter coordinates. -/
theorem exists_smooth_zero_level_chart {r n : ℕ} {U : Set (Space (r + n))}
    (hU : IsOpen U) (F : Space (r + n) → Space n)
    (hF : ContDiffOn ℝ ∞ F U)
    (hreg : ∀ z ∈ U,
      Function.Bijective (fderiv ℝ (augmentedEquationMap F) z))
    (q₀ : Space r) (x₀ : Space n)
    (hroot : Fin.append q₀ x₀ ∈ U)
    (hzero : F (Fin.append q₀ x₀) = 0) :
    ∃ V : Set (Space r), IsOpen V ∧ q₀ ∈ V ∧
      ∃ ψ : Space r → Space (r + n),
        ContDiffOn ℝ ∞ ψ V ∧ ψ q₀ = Fin.append q₀ x₀ ∧
        ∀ q ∈ V, ψ q ∈ U ∧ parameterCoordinates (ψ q) = q ∧ F (ψ q) = 0 := by
  have hprefix : ContDiffOn ℝ ∞ (parameterCoordinates (r := r) (n := n)) U := by
    fun_prop [parameterCoordinates]
  have haug : ContDiffOn ℝ ∞ (augmentedEquationMap F) U := hprefix.prodMk hF
  obtain ⟨e, heSource, heSourceU, heFun, heSmooth⟩ :=
    exists_smooth_local_equiv_on hU (augmentedEquationMap F) haug hreg
      (Fin.append q₀ x₀) hroot
  let zeroSection : Space r → Space r × Space n := fun q => (q, 0)
  let V : Set (Space r) := zeroSection ⁻¹' e.target
  have hsection : ContDiffOn ℝ ∞ zeroSection V := by
    fun_prop
  have hV : IsOpen V := e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hprefix₀ : parameterCoordinates (Fin.append q₀ x₀) = q₀ := by
    ext i
    simp [parameterCoordinates]
  have hmap₀ : e (Fin.append q₀ x₀) = zeroSection q₀ := by
    rw [heFun]
    exact Prod.ext hprefix₀ hzero
  have hq₀ : q₀ ∈ V := by
    change zeroSection q₀ ∈ e.target
    rw [← hmap₀]
    exact e.map_source heSource
  let ψ : Space r → Space (r + n) := fun q => e.symm (zeroSection q)
  have hψ : ContDiffOn ℝ ∞ ψ V := by
    exact heSmooth.comp hsection (fun q hq => hq)
  have hψ₀ : ψ q₀ = Fin.append q₀ x₀ := by
    have hleft := e.left_inv heSource
    change e.symm (zeroSection q₀) = Fin.append q₀ x₀
    rw [← hmap₀]
    exact hleft
  refine ⟨V, hV, hq₀, ψ, hψ, hψ₀, ?_⟩
  intro q hq
  have hsource : ψ q ∈ e.source := by
    simpa [ψ] using e.map_target hq
  have hsourceU : ψ q ∈ U := by
    exact heSourceU hsource
  have hmap : augmentedEquationMap F (ψ q) = zeroSection q := by
    have hmap' := e.right_inv hq
    rw [heFun] at hmap'
    simpa [ψ] using hmap'
  have hcoords : parameterCoordinates (ψ q) = q := by
    exact congrArg Prod.fst (by simpa [ψ, zeroSection] using hmap)
  have heqzero : F (ψ q) = 0 := by
    exact congrArg Prod.snd (by simpa [ψ, zeroSection] using hmap)
  exact ⟨hsourceU, hcoords, heqzero⟩

end Hilbert16.ProjectionCount
