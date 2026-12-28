import Hilbert16.AdditiveA.Pending.DerivCauchy
import Hilbert16.AdditiveA.Pending.SegmentNorm
import Hilbert16.AdditiveA.Pending.TransformQuadratic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.PrimitiveModels
/-! # The fiber change is Lipschitz in the fiber coordinate -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `transform_analytic` restricted to the slice `u ↦ (x, u)` gives
differentiability in the fiber coordinate. The `regular` estimate gives
`‖deriv (transform) u - 1‖ ≤ 1 / 4` inside the state disk, hence the derivative has norm at most
`5 / 4 ≤ 2`. Every point on the segment from `u₂` to `u₁` is a convex combination of its endpoints,
so the segment stays in the half-radius disk. Applying `norm_sub_le_of_segment` gives the bound. -/
/-- On the half fiber disk the fiber change is `2`-Lipschitz in the fiber coordinate. -/
theorem transform_lipschitz {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    {u₁ u₂ : ℂ} (h₁ : ‖u₁‖ ≤ L.stateRadius / 2) (h₂ : ‖u₂‖ ≤ L.stateRadius / 2) :
    ‖L.transform upper q R x u₁ - L.transform upper q R x u₂‖ ≤ 2 * ‖u₁ - u₂‖ := by
  let H : ℂ → ℂ := L.transform upper q R x
  have hsegment_norm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖u₂ + (s : ℂ) * (u₁ - u₂)‖ ≤ L.stateRadius / 2 := by
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have hrewrite : u₂ + (s : ℂ) * (u₁ - u₂) =
        ((1 - s : ℝ) : ℂ) * u₂ + (s : ℂ) * u₁ := by
      push_cast
      ring
    calc
      ‖u₂ + (s : ℂ) * (u₁ - u₂)‖ =
          ‖((1 - s : ℝ) : ℂ) * u₂ + (s : ℂ) * u₁‖ := by rw [hrewrite]
      _ ≤ ‖((1 - s : ℝ) : ℂ) * u₂‖ + ‖(s : ℂ) * u₁‖ := norm_add_le _ _
      _ = (1 - s) * ‖u₂‖ + s * ‖u₁‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith : 0 ≤ 1 - s), abs_of_nonneg hs0]
      _ ≤ (1 - s) * (L.stateRadius / 2) + s * (L.stateRadius / 2) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left h₂ (by linarith))
          (mul_le_mul_of_nonneg_left h₁ hs0)
      _ = L.stateRadius / 2 := by ring
  have hderiv : ∀ z : ℂ, ‖z‖ ≤ L.stateRadius / 2 →
      HasDerivAt H (deriv H z) z := by
    intro z hz
    have hzball : ‖z‖ < L.stateRadius := by
      have hr := L.stateRadius_positive
      linarith
    have hjoint : DifferentiableAt ℂ
        (fun y : AdditiveLateralPoint S × ℂ => L.transform upper q R y.1 y.2) (x, z) :=
      ((L.transform_analytic upper q R hq hR) (x, z) ⟨hx, hzball⟩).differentiableAt
    have hline : DifferentiableAt ℂ (fun w : ℂ => (x, w)) z :=
      (differentiableAt_const x).prodMk differentiableAt_id
    have hslice : DifferentiableAt ℂ H z := by
      have hcomp := hjoint.comp z hline
      simpa [H, Function.comp_def] using hcomp
    exact hslice.hasDerivAt
  have hderiv_bound : ∀ z : ℂ, ‖z‖ ≤ L.stateRadius / 2 → ‖deriv H z‖ ≤ 2 := by
    intro z hz
    have hzball : ‖z‖ < L.stateRadius := by
      have hr := L.stateRadius_positive
      linarith
    have hregular : ‖deriv H z - 1‖ ≤ 1 / 4 := by
      simpa [H] using L.regular upper q R x z hq hR hx hzball
    calc
      ‖deriv H z‖ = ‖(deriv H z - 1) + 1‖ := by congr 1; ring
      _ ≤ ‖deriv H z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 := by simpa using add_le_add_right hregular 1
      _ ≤ 2 := by norm_num
  have hH : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt H (deriv H (u₂ + (s : ℂ) * (u₁ - u₂)))
        (u₂ + (s : ℂ) * (u₁ - u₂)) := by
    intro s hs
    exact hderiv _ (hsegment_norm s hs)
  have hM : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖deriv H (u₂ + (s : ℂ) * (u₁ - u₂))‖ ≤ 2 := by
    intro s hs
    exact hderiv_bound _ (hsegment_norm s hs)
  have hseg := norm_sub_le_of_segment (H := H) (H' := fun z => deriv H z)
    (A := u₂) (B := u₁) (M := 2) hH hM
  simpa [H] using hseg

end Hilbert16.AdditiveA
