import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Challenge
/-! # Signed state translations with moving centers -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

def signedShear (c : ℝ → ℝ) (σ : ℝ) (q : Plane) : Plane :=
  (q.1, σ * (q.2 - c q.1))

def signedShearInverse (c : ℝ → ℝ) (σ : ℝ) (q : Plane) : Plane :=
  (q.1, c q.1 + σ * q.2)

theorem signedShear_leftInverse (c : ℝ → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Function.LeftInverse (signedShearInverse c σ) (signedShear c σ) := by
  intro q
  rcases hσ with rfl | rfl <;> ext <;> simp [signedShear, signedShearInverse]

theorem signedShear_rightInverse (c : ℝ → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Function.RightInverse (signedShearInverse c σ) (signedShear c σ) := by
  intro q
  rcases hσ with rfl | rfl <;> ext <;> simp [signedShear, signedShearInverse]

theorem signedShear_bijective (c : ℝ → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Function.Bijective (signedShear c σ) :=
  ⟨(signedShear_leftInverse c hσ).injective, (signedShear_rightInverse c hσ).surjective⟩

def signedShearLinear (σ k : ℝ) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (σ • ((ContinuousLinearMap.snd ℝ ℝ ℝ) - k • (ContinuousLinearMap.fst ℝ ℝ ℝ)))

theorem signedShearLinear_apply (σ k : ℝ) (v : Plane) :
    signedShearLinear σ k v = (v.1, σ * (v.2 - k * v.1)) := by
  rfl

theorem signedShearLinear_bijective {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℝ) :
    Function.Bijective (signedShearLinear σ k) := by
  change Function.Bijective (signedShear (fun t => k * t) σ)
  exact signedShear_bijective _ hσ

theorem signedShear_hasFDerivAt {c : ℝ → ℝ} {σ : ℝ} {q : Plane}
    (hc : DifferentiableAt ℝ c q.1) :
    HasFDerivAt (signedShear c σ) (signedShearLinear σ (deriv c q.1)) q := by
  have hcenter := hc.hasDerivAt.comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  exact (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).sub hcenter).const_smul σ)

theorem signedShear_analyticAt {c : ℝ → ℝ} (σ : ℝ) {q : Plane}
    (hc : AnalyticAt ℝ c q.1) : AnalyticAt ℝ (signedShear c σ) q :=
  analyticAt_fst.prod (analyticAt_const.mul (analyticAt_snd.sub (hc.comp analyticAt_fst)))

/-- The moving-center derivative is part of the exact Euler-clock field.
Source: 09-subdivision.tex:164–174. -/
theorem signedShear_field_identity {c : ℝ → ℝ} {σ : ℝ}
    {q v : Plane} {w R : ℝ} (hc : DifferentiableAt ℝ c q.1)
    (hclock : v.1 = w) (hfield : q.1 * v.2 = w * R) :
    (signedShear c σ q).1 *
      (fderiv ℝ (signedShear c σ) q v).2 =
        w * (σ * R - σ * q.1 * deriv c q.1) := by
  rw [(signedShear_hasFDerivAt hc).fderiv, signedShearLinear_apply]
  dsimp [signedShear]
  rw [hclock]
  linear_combination σ * hfield

#print axioms signedShear_bijective
#print axioms signedShear_hasFDerivAt
#print axioms signedShear_field_identity

end Hilbert16.ScalarSubdivision
