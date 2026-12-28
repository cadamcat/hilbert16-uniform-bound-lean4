import Hilbert16.MixedLayers.GeometricGevreyDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:737–768`.

At radius rho/(1+mass_i), T.coefficient bounds the normalized q coefficient by v_i*(1+mass_i)^q/rho^q. D.moments q multiplied by the constant rho^(-q) is summable; norm comparison proves complex summability.
Constants: every fixed q; no infinite Taylor series of the actual sum is used. -/
theorem gevrey_family_coefficient_summable {I : Type*} (D : GeometricGevreyData I) (T : NormalizedTaylorCalculus) :
    ∀ f : I → ℂ → ℂ, GeometricGevreyFamily D f → ∀ q,
    Summable (fun i => gevreyTaylorCoefficient (f i) q) := by
  intro f hf q
  have hm := D.moments q
  have hscale : Summable (fun i =>
      (D.majorant i * (1 + (D.mass i : ℝ)) ^ q) / D.radius ^ q) := by
    simpa [div_eq_mul_inv, mul_comm] using hm.mul_left (D.radius ^ q)⁻¹
  apply Summable.of_norm_bounded hscale
  intro i
  let R : ℝ := D.radius / (1 + (D.mass i : ℝ))
  have hmass : 0 < 1 + (D.mass i : ℝ) := by positivity
  have hR : 0 < R := by
    dsimp [R]
    exact div_pos D.radius_positive hmass
  have hcoeff := T.coefficient (f i) R (D.majorant i) hR (D.nonnegative i)
    (hf.analytic i) (fun h hh => hf.disk_bound i h (by simpa [R] using hh)) q
  have hformula : D.majorant i / R ^ q =
      (D.majorant i * (1 + (D.mass i : ℝ)) ^ q) / D.radius ^ q := by
    dsimp [R]
    rw [div_pow, div_div_eq_mul_div]
  rw [hformula] at hcoeff
  exact hcoeff

end Hilbert16.MixedLayers
