import Hilbert16.MixedLayers.GeometricGevreyDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:737–768`.

For r=norm(h)/R<=1/2, coefficient norms and norm_mul give a geometric term bound C*r^q. hsum gives its actual sum. Apply norm_sub_le_of_geometric_bound_of_hasSum at J+1, reverse the subtraction and use1/(1-r)<=2.
Constants: uniform2*C*r^(J+1), all J including0. -/
theorem gevrey_taylor_remainder (hcoeff : ∀ (f : ℂ → ℂ) (R C : ℝ), 0 < R → 0 ≤ C →
      AnalyticOnNhd ℂ f (Metric.closedBall 0 R) → (∀ h, ‖h‖ ≤ R → ‖f h‖ ≤ C) →
      ∀ q, ‖gevreyTaylorCoefficient f q‖ ≤ C / R ^ q)
    (hsum : ∀ (f : ℂ → ℂ) (R : ℝ), 0 < R → AnalyticOnNhd ℂ f (Metric.closedBall 0 R) →
      ∀ h, ‖h‖ < R → HasSum (fun q => gevreyTaylorCoefficient f q * h ^ q) (f h)) :
    ∀ (f : ℂ → ℂ) (R C : ℝ), 0 < R → 0 ≤ C →
    AnalyticOnNhd ℂ f (Metric.closedBall 0 R) → (∀ h, ‖h‖ ≤ R → ‖f h‖ ≤ C) →
    ∀ J h, ‖h‖ ≤ R / 2 → ‖f h - gevreyTaylorPolynomial f J h‖ ≤ 2 * C * (‖h‖ / R) ^ (J + 1) := by
  intro f R C hR hC hf hbound J h hh
  let r : ℝ := ‖h‖ / R
  have hr0 : 0 ≤ r := by
    dsimp [r]
    positivity
  have hrle : r ≤ 1 / 2 := by
    dsimp [r]
    apply (div_le_iff₀ hR).2
    nlinarith
  have hrlt : r < 1 := by linarith
  have hhR : ‖h‖ < R := by nlinarith [hR]
  have hseries := hsum f R hR hf h hhR
  have hterm : ∀ q : ℕ,
      ‖gevreyTaylorCoefficient f q * h ^ q‖ ≤ C * r ^ q := by
    intro q
    calc
      ‖gevreyTaylorCoefficient f q * h ^ q‖ =
          ‖gevreyTaylorCoefficient f q‖ * ‖h‖ ^ q := by
        rw [norm_mul, norm_pow]
      _ ≤ (C / R ^ q) * ‖h‖ ^ q :=
        mul_le_mul_of_nonneg_right (hcoeff f R C hR hC hf hbound q)
          (pow_nonneg (norm_nonneg h) q)
      _ = C * r ^ q := by
        dsimp [r]
        rw [div_pow]
        field_simp [ne_of_gt hR]
  have htail := norm_sub_le_of_geometric_bound_of_hasSum hrlt hterm hseries (J + 1)
  have htail' :
      ‖f h - gevreyTaylorPolynomial f J h‖ ≤ C * r ^ (J + 1) / (1 - r) := by
    simpa [gevreyTaylorPolynomial, norm_sub_rev] using htail
  have hnum : 0 ≤ C * r ^ (J + 1) :=
    mul_nonneg hC (pow_nonneg hr0 _)
  have hden : 0 < 1 - r := by linarith
  have hgeom : C * r ^ (J + 1) / (1 - r) ≤ 2 * C * r ^ (J + 1) := by
    apply (div_le_iff₀ hden).2
    have hfactor : 1 ≤ 2 * (1 - r) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hfactor hnum]
  calc
    ‖f h - gevreyTaylorPolynomial f J h‖ ≤ C * r ^ (J + 1) / (1 - r) := htail'
    _ ≤ 2 * C * r ^ (J + 1) := hgeom
    _ = 2 * C * (‖h‖ / R) ^ (J + 1) := by
      dsimp [r]

end Hilbert16.MixedLayers
