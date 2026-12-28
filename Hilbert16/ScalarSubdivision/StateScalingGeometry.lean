import Mathlib.Analysis.Calculus.Deriv.Inv
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.SignedShear
/-! # State scaling with its exact moving-scale derivative -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

def stateScaling (s : ℝ → ℝ) (q : Plane) : Plane := (q.1, q.2 / s q.1)

def stateScalingInverse (s : ℝ → ℝ) (q : Plane) : Plane := (q.1, s q.1 * q.2)

theorem stateScaling_leftInverse (s : ℝ → ℝ) (q : Plane) (hs : s q.1 ≠ 0) :
    stateScalingInverse s (stateScaling s q) = q := by
  ext <;> simp only [stateScaling, stateScalingInverse]
  field_simp

theorem stateScaling_rightInverse (s : ℝ → ℝ) (q : Plane) (hs : s q.1 ≠ 0) :
    stateScaling s (stateScalingInverse s q) = q := by
  ext <;> simp [stateScaling, stateScalingInverse, hs]

def stateScalingLinear (s k : ℝ) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (s⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ - k • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem stateScalingLinear_apply (s k : ℝ) (v : Plane) :
    stateScalingLinear s k v = (v.1, v.2 / s - k * v.1) := by
  change (v.1, s⁻¹ * v.2 - k * v.1) = _
  congr 1
  rw [div_eq_mul_inv, mul_comm s⁻¹]

theorem stateScalingLinear_bijective {s : ℝ} (hs : s ≠ 0) (k : ℝ) :
    Function.Bijective (stateScalingLinear s k) := by
  constructor
  · intro v w h
    have hf : v.1 = w.1 := by
      simpa only [stateScalingLinear_apply] using congrArg Prod.fst h
    have hg := congrArg Prod.snd h
    simp only [stateScalingLinear_apply] at hg
    apply Prod.ext hf
    have hmul := congrArg (fun t : ℝ => t * s) hg
    rw [hf] at hmul
    field_simp at hmul
    nlinarith
  · intro w
    refine ⟨(w.1, s * (w.2 + k * w.1)), ?_⟩
    rw [stateScalingLinear_apply]
    ext <;> simp [hs]

theorem stateScaling_hasFDerivAt {s : ℝ → ℝ} {q : Plane}
    (ha : DifferentiableAt ℝ s q.1) (hs : s q.1 ≠ 0) :
    HasFDerivAt (stateScaling s)
      (stateScalingLinear (s q.1) (q.2 * deriv s q.1 / (s q.1) ^ 2)) q := by
  have hi := (ha.hasDerivAt.inv hs).comp_hasFDerivAt q
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).mul hi)
  convert h using 1
  · funext v
    exact Prod.ext rfl (div_eq_mul_inv _ _)
  · ext v <;> simp [stateScalingLinear, div_eq_mul_inv] <;> ring

theorem stateScaling_analyticAt {s : ℝ → ℝ} {q : Plane}
    (ha : AnalyticAt ℝ s q.1) (hs : s q.1 ≠ 0) : AnalyticAt ℝ (stateScaling s) q :=
  analyticAt_fst.prod (analyticAt_snd.div (ha.comp analyticAt_fst) hs)

/-- Scaling the state retains the logarithmic derivative of its moving
scale in the exact Euler field. Source: 09-subdivision.tex:271–280. -/
theorem stateScaling_field_identity {s : ℝ → ℝ} {q v : Plane} {w R : ℝ}
    (ha : DifferentiableAt ℝ s q.1) (hs : s q.1 ≠ 0)
    (hclock : v.1 = w) (hfield : q.1 * v.2 = w * R) :
    (stateScaling s q).1 * (fderiv ℝ (stateScaling s) q v).2 =
      w * (R / s q.1 - q.1 * deriv s q.1 / s q.1 * (stateScaling s q).2) := by
  rw [(stateScaling_hasFDerivAt ha hs).fderiv, stateScalingLinear_apply]
  dsimp only [stateScaling]
  rw [hclock]
  field_simp
  linear_combination s q.1 * hfield

#print axioms stateScaling_leftInverse
#print axioms stateScalingLinear_bijective
#print axioms stateScaling_hasFDerivAt
#print axioms stateScaling_field_identity

end Hilbert16.ScalarSubdivision
