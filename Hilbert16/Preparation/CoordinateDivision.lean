import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Hilbert16.Preparation.AnalyticDividedDifference
import Hilbert16.Preparation.Statements
/-!
# Division by a coordinate

An analytic function vanishing on a coordinate hyperplane is divisible by
that coordinate with an analytic quotient. A jointly analytic divided
difference supplies the quotient after projecting onto the hyperplane.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- Vanishing on a coordinate hyperplane gives an analytic coordinate quotient. -/
theorem AnalyticAt.exists_coordinateDivision {n : ℕ} {f : Space n → ℝ}
    (hf : AnalyticAt ℝ f 0) (i : Fin n)
    (hzero : ∀ᶠ x in 𝓝 (0 : Space n), x i = 0 → f x = 0) :
    ∃ g : Space n → ℝ, AnalyticAt ℝ g 0 ∧
      ∀ᶠ x in 𝓝 (0 : Space n), f x = x i * g x := by
  classical
  obtain ⟨G, hG, hfactor⟩ := AnalyticAt.exists_analyticDividedDifference hf
  let e : Space n := Pi.single i 1
  let P : Space n →L[ℝ] Space n :=
    ContinuousLinearMap.id ℝ (Space n) - (ContinuousLinearMap.proj i).smulRight e
  let L : Space n →L[ℝ] (Space n × Space n) :=
    P.prod (ContinuousLinearMap.id ℝ (Space n))
  have hP (x : Space n) : P x = x - x i • e := rfl
  have hPi (x : Space n) : (P x) i = 0 := by
    simp only [hP, Pi.sub_apply, Pi.smul_apply, e, Pi.single_eq_same,
      smul_eq_mul, mul_one, sub_self]
  have hP_tendsto : Tendsto P (𝓝 (0 : Space n)) (𝓝 0) := by
    simpa only [map_zero] using P.continuous.tendsto (0 : Space n)
  have hL_tendsto : Tendsto L (𝓝 (0 : Space n)) (𝓝 0) := by
    simpa only [map_zero] using L.continuous.tendsto (0 : Space n)
  have hGL : AnalyticAt ℝ (fun x => G (L x)) 0 :=
    hG.comp_of_eq (L.analyticAt 0) (map_zero L)
  let g : Space n → ℝ := fun x => G (L x) e
  refine ⟨g, ((ContinuousLinearMap.apply ℝ ℝ e).analyticAt _).comp hGL, ?_⟩
  filter_upwards [hL_tendsto.eventually hfactor, hP_tendsto.eventually hzero] with x hx hz
  have hzeroP : f (P x) = 0 := hz (hPi x)
  have hsub : x - P x = x i • e := by
    rw [hP]
    exact sub_sub_cancel x (x i • e)
  calc
    f x = f x - f (P x) := by rw [hzeroP, sub_zero]
    _ = G (L x) (x - P x) := hx
    _ = x i * g x := by simp only [hsub, map_smul, smul_eq_mul, g]

end Hilbert16.Preparation
