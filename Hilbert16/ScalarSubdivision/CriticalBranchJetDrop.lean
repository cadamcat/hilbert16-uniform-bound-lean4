import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchInnerData
import Hilbert16.ScalarSubdivision.CriticalBranchInnerField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.CriticalBranchRemainders
import Hilbert16.ScalarSubdivision.InnerJetPerturbations
import Hilbert16.ScalarSubdivision.InnerPolynomialBounds
import Hilbert16.ScalarSubdivision.ScaledTaylorRemainders
/-! # Actual lower-order inner jets in the small-slope regime -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

/-- Fixed compact coefficient data determine the error cutoff and slope
margin before any particular center point or lower-jet restriction.
The resulting lower-order bound is for the full actual inner field.
Source: 09-subdivision.tex:487–510. -/
theorem small_slope_inner_jet_drop (C : RegularCriticalBranch P B n θ)
    (hn : 0 < n) {K H : ℝ} (hK : 1 ≤ K) (hH : 0 < H) :
    ∃ c δ α : ℝ, 0 < c ∧ 0 < δ ∧ 0 < α ∧
      ∀ q ∈ C.center.base, ∀ s : ℝ, 0 < s → s ≤ δ → 0 < C.radius q →
        (K⁻¹ * s ≤ C.radius q ∧ C.radius q ≤ K * s) →
        ∀ h γ : ℝ, h ≠ 0 → |γ / C.innerLeading q h s| ≤ α →
          ∀ t ∈ Icc (-H) H,
            c / 2 * |C.innerLeading q h s| ≤
              ∑ j ∈ Finset.range (n + 1),
                ‖iteratedDeriv j (C.innerExtension q h s γ) (t : ℂ)‖ := by
  have hκ : 0 < (K ^ (n + 1))⁻¹ := inv_pos.mpr (pow_pos (zero_lt_one.trans_le hK) _)
  obtain ⟨c, hc, hmargin⟩ :=
    inner_polynomial_jet_lower_bound_stable n (K ^ (n + 1)) ((K ^ (n + 1))⁻¹) H hκ
  let J := scaledRemainderJetConstant (n + 2) n H C.remainderConstant
  have hJ : 0 < J := scaledRemainderJetConstant_positive _ _ hH C.remainderConstant_positive
  let δ := min (B.radius / (4 * H)) (c / (4 * J))
  let α := c / (4 * (n + 1 : ℕ) * (H + 1))
  have hδ : 0 < δ := lt_min (div_pos B.radius_positive (by positivity)) (by positivity)
  have hα : 0 < α := by dsimp [α]; positivity
  refine ⟨c, δ, α, hc, hδ, hα, ?_⟩
  intro q hq s hs hsδ hpos hcompare h γ hh hslope t ht
  have hroom : s * (2 * H) ≤ B.radius / 2 := by
    have h := (le_div_iff₀ (show 0 < 4 * H by positivity)).mp
      (hsδ.trans (min_le_left _ _))
    nlinarith
  have hbudget : J * s ≤ c / 4 := by
    have h := (le_div_iff₀ (show 0 < 4 * J by positivity)).mp
      (hsδ.trans (min_le_right _ _))
    nlinarith
  obtain ⟨E, hE, heq, _, hjets⟩ := C.exists_inner_field_error hq hs hH hroom h γ
  have htH : ‖(t : ℂ)‖ ≤ H := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_le.mpr ht
  have htmem : (t : ℂ) ∈ Metric.ball (0 : ℂ) (2 * H) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hEt : ContDiffAt ℂ n E (t : ℂ) := (hE _ htmem).contDiffAt
  have hsmall : ∑ j ∈ Finset.range (n + 1), ‖iteratedDeriv j E (t : ℂ)‖ ≤ c / 4 :=
    (hjets n (t : ℂ) (by linarith)).trans hbudget
  have hdrift : (n + 1 : ℕ) * (‖(γ / C.innerLeading q h s : ℝ)‖ * (H + 1)) ≤ c / 4 := by
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (n + 1 : ℕ) * (α * (H + 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hslope (by linarith)) (by positivity)
      _ = c / 4 := by dsimp [α]; field_simp
  have hbound := hmargin (C.innerCoefficients s q)
    (C.innerCoefficients_mem_centered hn hq hK hpos hcompare) t ht E
    ((γ / C.innerLeading q h s : ℝ) : ℂ) (c / 4) hEt hsmall
    (by simpa only [Complex.norm_real] using (show c / 4 +
      (n + 1 : ℕ) * (‖(γ / C.innerLeading q h s : ℝ)‖ * (H + 1)) ≤ c / 2 by linarith))
  have hL : (C.innerLeading q h s : ℂ) ≠ 0 := by
    exact_mod_cast C.innerLeading_ne_zero hq hh (ne_of_gt hs)
  have hfun : C.innerExtension q h s γ = fun z : ℂ => (C.innerLeading q h s : ℂ) *
      ((innerMonicPolynomial (C.innerCoefficients s q)).eval z + E z -
        ((γ / C.innerLeading q h s : ℝ) : ℂ) * z) := by
    funext z
    rw [heq z]
    push_cast
    field_simp
    <;> ring
  simp only [hfun, iteratedDeriv_const_mul_field, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, ← Finset.mul_sum]
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left hbound (abs_nonneg (C.innerLeading q h s))

end RegularCriticalBranch

#print axioms RegularCriticalBranch.small_slope_inner_jet_drop

end Hilbert16.ScalarSubdivision
