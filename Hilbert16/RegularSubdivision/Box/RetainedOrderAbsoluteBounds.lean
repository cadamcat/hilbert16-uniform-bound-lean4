import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.RegularSubdivision.Box.ReclockedUniformBoxes
import Hilbert16.ScalarSubdivision.ActualRetainedOrderBoxes
import Hilbert16.ScalarSubdivision.ActualSmallSlopeBoxes
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchInnerField
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.StateScaling
/-! # Absolute inner-box bounds in the actual prepared Euler clock -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem weighted_leading_scale_le_reg {L γ h α Γ : ℝ}
    (hL : L ≠ 0) (hα : 0 < α) (hslope : α ≤ |γ / L|) (hγ : |h * γ| ≤ Γ) :
    |h| * |L| ≤ Γ / α := by
  rw [abs_div] at hslope
  have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ (abs_pos.mpr hL)).mp hslope) (abs_nonneg h)
  rw [abs_mul] at hγ
  apply (le_div_iff₀ hα).mpr
  nlinarith

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

/-- The absolute bound uses the logarithmic drift AFTER the actual
clock change. The old drift need not be bounded separately.
Source: 09-subdivision.tex:516–541. -/
theorem reclocked_retained_inner_absolute_bound_reg (C : RegularCriticalBranch P B n θ)
    (s : Space (a + 1) → ℝ)
    (D : StateScalingDomain C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)))
    (Q : UniformBoxForm (stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D))
    (hscale : Q.scale = fun p τ => ((n + 1).factorial : ℝ) / 2 *
      |C.innerLeading (Fin.snoc p τ) 1 (s (Fin.snoc p τ))|)
    (c : Space a → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (E : ClockChangeDomain (stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D) c σ)
    {α Γ : ℝ} (hα : 0 < α) (hΓ : 0 ≤ Γ)
    (hdata : ∀ x ∈ E.region,
      let q := clockBasePoint P x
      α ≤ |innerScalingSlope s q / C.innerLeading q 1 (s q)| ∧
        |(σ * ((clockChangePiece
          (stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D) c hσ E).coordinate x).1 /
            (P.coordinate x).1) * innerScalingSlope s q| ≤ Γ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ E.region,
      ∀ z ∈ Metric.ball (0 : ℂ) (2 * Q.radius),
        ‖(reclockedUniformBox_reg Q c hσ E).extension
          (fun j => x (Fin.castAdd 2 j))
          ((clockChangePiece
            (stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D) c hσ E).coordinate x).1 z‖ ≤ M := by
  let C₀ : ℝ := ((n + 1).factorial : ℝ) / 2
  let M := 1 + Q.constant * C₀ * (Γ / α)
  have hc : 0 < C₀ := by dsimp only [C₀]; positivity
  have hM : 0 < M := by
    have hnonneg : 0 ≤ Q.constant * C₀ * (Γ / α) :=
      mul_nonneg (mul_nonneg Q.constant_positive.le hc.le) (div_nonneg hΓ hα.le)
    dsimp only [M]
    linarith
  refine ⟨M, hM, ?_⟩
  intro x hx z hz
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let R := stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D
  let τ := ((clockChangePiece R c hσ E).coordinate x).1
  let q := clockBasePoint P x
  have hclock : c p + σ * τ = (P.coordinate x).1 := clockChangePiece_inverse_clock_reg c hσ E x
  have hq : Fin.snoc p (P.coordinate x).1 = q := (clockBasePoint_eq P x).symm
  have hs : s q ≠ 0 := by
    simpa only [q, clockBasePoint_eq, C.positiveCenterPiece_coordinate] using D.scale_nonzero x (E.subset hx)
  have hL : C.innerLeading q 1 (s q) ≠ 0 :=
    C.innerLeading_ne_zero ((D.subset (E.subset hx)).2.1) one_ne_zero hs
  have hweight := weighted_leading_scale_le_reg hL hα (hdata x hx).1 (hdata x hx).2
  have hupper := ((reclockedUniformBox_reg Q c hσ E).estimates x hx).2.1 z hz
  change _ ≤ Q.constant * (|σ * τ / (c p + σ * τ)| * Q.scale p (c p + σ * τ)) at hupper
  rw [hclock, hscale] at hupper
  simp only [hq] at hupper
  have hscaled : Q.constant * (|σ * τ / (P.coordinate x).1| *
      (C₀ * |C.innerLeading q 1 (s q)|)) ≤ Q.constant * C₀ * (Γ / α) := by
    calc
      _ = (Q.constant * C₀) *
          (|σ * τ / (P.coordinate x).1| * |C.innerLeading q 1 (s q)|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hweight (mul_nonneg Q.constant_positive.le hc.le)
  exact (hupper.trans hscaled).trans (by dsimp only [M]; linarith)

end RegularCriticalBranch

#print axioms weighted_leading_scale_le_reg
#print axioms RegularCriticalBranch.reclocked_retained_inner_absolute_bound_reg

end Hilbert16.ScalarSubdivision
