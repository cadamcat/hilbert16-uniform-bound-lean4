import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.SignedShear
/-! # Signed changes of Euler-clock center -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

def signedClock (c σ : ℝ) (q : Plane) : Plane :=
  (σ * (q.1 - c), q.2)

def signedClockInverse (c σ : ℝ) (q : Plane) : Plane :=
  (c + σ * q.1, q.2)

theorem signedClock_leftInverse (c : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Function.LeftInverse (signedClockInverse c σ) (signedClock c σ) := by
  intro q
  rcases hσ with rfl | rfl <;> ext <;> simp [signedClock, signedClockInverse]

theorem signedClock_rightInverse (c : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Function.RightInverse (signedClockInverse c σ) (signedClock c σ) := by
  intro q
  rcases hσ with rfl | rfl <;> ext <;> simp [signedClock, signedClockInverse]

theorem signedClock_bijective (c : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Function.Bijective (signedClock c σ) :=
  ⟨(signedClock_leftInverse c hσ).injective, (signedClock_rightInverse c hσ).surjective⟩

def signedClockLinear (σ : ℝ) : Plane →L[ℝ] Plane :=
  (σ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem signedClockLinear_apply (σ : ℝ) (v : Plane) :
    signedClockLinear σ v = (σ * v.1, v.2) := rfl

theorem signedClockLinear_bijective {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Function.Bijective (signedClockLinear σ) := by
  have heq : (signedClockLinear σ : Plane → Plane) = signedClock 0 σ := by
    funext q
    simp only [signedClockLinear_apply, signedClock, sub_zero]
  rw [heq]
  exact signedClock_bijective 0 hσ

theorem signedClock_hasFDerivAt (c σ : ℝ) (q : Plane) :
    HasFDerivAt (signedClock c σ) (signedClockLinear σ) q := by
  exact (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub_const c).const_smul σ).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q))

theorem signedClock_analyticAt (c σ : ℝ) (q : Plane) :
    AnalyticAt ℝ (signedClock c σ) q :=
  (analyticAt_const.mul (analyticAt_fst.sub analyticAt_const)).prod analyticAt_snd

/-- Changing the Euler center multiplies the scalar field by the signed
ratio of the new clock to the old clock. Source: 09-subdivision.tex:78–105. -/
theorem signedClock_field_identity {c σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {q v : Plane} {w R : ℝ} (hq : q.1 ≠ 0)
    (hfield : q.1 * v.2 = w * R) :
    (signedClock c σ q).1 * (fderiv ℝ (signedClock c σ) q v).2 =
      (σ * w) * (σ * (signedClock c σ q).1 / q.1 * R) := by
  rw [(signedClock_hasFDerivAt c σ q).fderiv, signedClockLinear_apply]
  dsimp [signedClock]
  rcases hσ with rfl | rfl
  · field_simp
    linear_combination (q.1 - c) * hfield
  · field_simp
    linear_combination -(q.1 - c) * hfield

/-- The multiplier depends only on the difference of the two centers;
the sign used to make the clock positive cancels. -/
theorem signedClock_multiplier (c : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (q : Plane) :
    σ * (signedClock c σ q).1 / q.1 = (q.1 - c) / q.1 := by
  rcases hσ with rfl | rfl <;> simp [signedClock]

#print axioms signedClock_bijective
#print axioms signedClock_hasFDerivAt
#print axioms signedClock_field_identity

end Hilbert16.ScalarSubdivision
