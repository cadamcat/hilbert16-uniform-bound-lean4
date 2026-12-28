import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.SignedClock
/-! # Actual uniform boxes under a change of Euler clock -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

theorem clockChangePiece_inverse_clock_reg (c : Space a → ℝ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (D : ClockChangeDomain P c σ) (x : Space (a + 2)) :
    c (fun j => x (Fin.castAdd 2 j)) + σ * ((clockChangePiece P c hσ D).coordinate x).1 =
      (P.coordinate x).1 := by
  change (signedClockInverse _ σ (signedClock _ σ (P.coordinate x))).1 = _
  rw [signedClock_leftInverse _ hσ]

def reclockedBoxExtension_reg (B : UniformBoxForm P) (c : Space a → ℝ) (σ : ℝ)
    (p : Space a) (τ : ℝ) (z : ℂ) : ℂ :=
  (σ * τ / (c p + σ * τ) : ℝ) * B.extension p (c p + σ * τ) z

/-- A clock change preserves the state disk and jet order. The actual
scale acquires the absolute value of the exact clock multiplier.
Source: 09-subdivision.tex:78–105,350–353. -/
def reclockedUniformBox_reg (B : UniformBoxForm P) (c : Space a → ℝ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (D : ClockChangeDomain P c σ) :
    UniformBoxForm (clockChangePiece P c hσ D) where
  order := B.order
  radius := B.radius
  constant := B.constant
  radius_positive := B.radius_positive
  constant_positive := B.constant_positive
  scale p τ := |σ * τ / (c p + σ * τ)| * B.scale p (c p + σ * τ)
  scale_positive x hx := by
    rw [clockChangePiece_inverse_clock_reg c hσ D]
    have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    exact mul_pos (abs_pos.mpr (div_ne_zero
      (mul_ne_zero hσne (ne_of_gt (D.positive_clock x hx)))
      (ne_of_gt (P.positive_clock x (D.subset hx))))) (B.scale_positive x (D.subset hx))
  extension := reclockedBoxExtension_reg B c σ
  analytic p τ z hz := (analyticAt_const.mul (B.analytic p (c p + σ * τ) z hz))
  actual x hx := by
    let p : Space a := fun j => x (Fin.castAdd 2 j)
    have hstate : ((clockChangePiece P c hσ D).coordinate x).2 = (P.coordinate x).2 := rfl
    have hi : signedClockInverse (c p) σ ((clockChangePiece P c hσ D).coordinate x) =
        P.coordinate x := signedClock_leftInverse _ hσ _
    change (σ * ((clockChangePiece P c hσ D).coordinate x).1 /
        (c p + σ * ((clockChangePiece P c hσ D).coordinate x).1) : ℝ) *
        B.extension p (c p + σ * ((clockChangePiece P c hσ D).coordinate x).1)
          ((clockChangePiece P c hσ D).coordinate x).2 = _
    rw [clockChangePiece_inverse_clock_reg c hσ D, hstate, B.actual x (D.subset hx)]
    change _ = (clockChangeScalar P c σ p ((clockChangePiece P c hσ D).coordinate x) : ℂ)
    rw [clockChangeScalar, hi, Complex.ofReal_mul]
  estimates x hx := by
    let p : Space a := fun j => x (Fin.castAdd 2 j)
    let τ := ((clockChangePiece P c hσ D).coordinate x).1
    have hclock : c p + σ * τ = (P.coordinate x).1 := clockChangePiece_inverse_clock_reg c hσ D x
    have hstate : ((clockChangePiece P c hσ D).coordinate x).2 = (P.coordinate x).2 := rfl
    refine ⟨(B.estimates x (D.subset hx)).1, ?_, ?_⟩
    · intro z hz
      change ‖(σ * τ / (c p + σ * τ) : ℝ) * B.extension p (c p + σ * τ) z‖ ≤ _
      rw [hclock, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hb := (B.estimates x (D.subset hx)).2.1 z hz
      calc
        _ ≤ |σ * τ / (P.coordinate x).1| * (B.constant * B.scale p (P.coordinate x).1) :=
          mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ = _ := by dsimp only [τ, p]; ring
    · change |σ * τ / (c p + σ * τ)| * B.scale p (c p + σ * τ) ≤
        ∑ j ∈ Finset.range (B.order + 1),
          ‖iteratedDeriv j (reclockedBoxExtension_reg B c σ p τ) _‖
      have hfun : reclockedBoxExtension_reg B c σ p τ = fun z : ℂ =>
          (σ * τ / (c p + σ * τ) : ℝ) * B.extension p (c p + σ * τ) z := rfl
      rw [hfun]
      simp only [iteratedDeriv_const_mul_field, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, ← Finset.mul_sum, hclock, hstate]
      exact mul_le_mul_of_nonneg_left (B.estimates x (D.subset hx)).2.2 (abs_nonneg _)

/-- An inherited absolute state-disk bound survives every uniformly
bounded clock multiplier. Source: 09-subdivision.tex:514–541. -/
theorem reclockedUniformBox_absolute_bound_reg (B : UniformBoxForm P) (c : Space a → ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (D : ClockChangeDomain P c σ) {M K : ℝ}
    (hbound : ∀ x ∈ P.region, ∀ z ∈ Metric.ball (0 : ℂ) (2 * B.radius),
      ‖B.extension (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 z‖ ≤ M)
    (hmult : ∀ x ∈ D.region,
      |σ * ((clockChangePiece P c hσ D).coordinate x).1 / (P.coordinate x).1| ≤ K)
    {x : Space (a + 2)} (hx : x ∈ D.region) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (2 * B.radius)) :
    ‖(reclockedUniformBox_reg B c hσ D).extension
      (fun j => x (Fin.castAdd 2 j)) ((clockChangePiece P c hσ D).coordinate x).1 z‖ ≤ K * M := by
  change ‖(σ * ((clockChangePiece P c hσ D).coordinate x).1 /
      (c _ + σ * ((clockChangePiece P c hσ D).coordinate x).1) : ℝ) *
      B.extension _ (c _ + σ * ((clockChangePiece P c hσ D).coordinate x).1) z‖ ≤ _
  rw [clockChangePiece_inverse_clock_reg c hσ D, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (hmult x hx) (hbound x (D.subset hx) z hz) (norm_nonneg _)
    ((abs_nonneg _).trans (hmult x hx))

#print axioms clockChangePiece_inverse_clock_reg
#print axioms reclockedUniformBox_reg
#print axioms reclockedUniformBox_absolute_bound_reg

end Hilbert16.ScalarSubdivision
