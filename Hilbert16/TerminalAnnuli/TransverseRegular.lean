import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.EndpointIntegrals.EndpointIdentities
import Hilbert16.EndpointIntegrals.FlowConstancy
/-!
# Transverse regularity of chart mismatches

A function of the form `log u - Ψ(log τ)` in a regular chart `(τ, u)` has
nonzero derivative. If it also vanishes along a solution of the field, its
derivative kills the field vector, so it is nonzero on the transverse
physical direction complementary to any clock in which the field is
transverse.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set Filter
open scoped Topology

theorem endpointPair_left_right (x : Space 4) :
    endpointPair (leftEndpoint x) (rightEndpoint x) = x := by
  funext idx
  fin_cases idx <;> rfl

/-- The logarithmic chart derivative, as an explicit linear map. -/
theorem log_chart_hasFDerivAt {g : Plane → Plane} {z : Plane} {g' : Plane →L[ℝ] Plane}
    (hg : HasFDerivAt g g' z) (hτ : 0 < (g z).1) (hu : 0 < (g z).2) :
    HasFDerivAt (fun w => Real.log (g w).1)
      (((g z).1)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp g') z ∧
    HasFDerivAt (fun w => Real.log (g w).2)
      (((g z).2)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp g') z := by
  constructor
  · have h1 : HasFDerivAt (fun w => (g w).1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp g') z :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z hg
    have h2 := h1.log hτ.ne'
    convert h2 using 1
  · have h1 : HasFDerivAt (fun w => (g w).2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp g') z :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z hg
    have h2 := h1.log hu.ne'
    convert h2 using 1

/-- In a regular chart, `d log u - c d log τ` never vanishes. -/
theorem log_chart_combination_ne_zero {g' : Plane →L[ℝ] Plane} (hbij : Function.Surjective g')
    {τ u : ℝ} (hu : 0 < u) (c : ℝ) :
    u⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp g' -
      c • (τ⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp g') ≠ 0 := by
  intro h
  obtain ⟨w, hw⟩ := hbij ((0 : ℝ), (1 : ℝ))
  have h1 := congrArg (fun L : Plane →L[ℝ] ℝ => L w) h
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    hw, smul_eq_mul, mul_zero, mul_one, sub_zero, ContinuousLinearMap.zero_apply] at h1
  exact (inv_pos.mpr hu).ne' h1

/-- A nonzero functional killing a vector transverse to a clock is nonzero on
the complementary transverse direction. -/
theorem functional_perp_ne_zero (ℓ : Plane →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (horizontal : Bool)
    (v : Plane) (hv : physicalClock horizontal v ≠ 0) (hℓv : ℓ v = 0) :
    ℓ (perpDirection horizontal) ≠ 0 := by
  intro hp
  have hbasis : ℓ ((1 : ℝ), (0 : ℝ)) = 0 ∧ ℓ ((0 : ℝ), (1 : ℝ)) = 0 := by
    cases horizontal
    · have hv2 : v.2 ≠ 0 := by simpa [physicalClock] using hv
      have hp' : ℓ ((1 : ℝ), (0 : ℝ)) = 0 := by simpa [perpDirection] using hp
      refine ⟨hp', ?_⟩
      have hdecomp : ((0 : ℝ), (1 : ℝ)) = v.2⁻¹ • v - (v.2⁻¹ * v.1) • ((1 : ℝ), (0 : ℝ)) := by
        ext <;> simp [hv2]
      rw [hdecomp, map_sub, map_smul, map_smul, hℓv, hp']
      simp
    · have hv1 : v.1 ≠ 0 := by simpa [physicalClock] using hv
      have hp' : ℓ ((0 : ℝ), (1 : ℝ)) = 0 := by simpa [perpDirection] using hp
      refine ⟨?_, hp'⟩
      have hdecomp : ((1 : ℝ), (0 : ℝ)) = v.1⁻¹ • v - (v.1⁻¹ * v.2) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp [hv1]
      rw [hdecomp, map_sub, map_smul, map_smul, hℓv, hp']
      simp
  apply hℓ
  refine ContinuousLinearMap.ext fun w => ?_
  have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hw, map_add, map_smul, map_smul, hbasis.1, hbasis.2]
  simp

#print axioms log_chart_combination_ne_zero
#print axioms functional_perp_ne_zero

end Hilbert16.TerminalAnnuli
