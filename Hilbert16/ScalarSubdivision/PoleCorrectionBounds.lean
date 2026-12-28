import Hilbert16.ScalarSubdivision.ComplexProductBounds
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.ReciprocalCorrections
/-! # Logarithmic derivative estimates for normalized pole products -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

theorem hasDerivAt_poleRatio (pole : ℂ) (large : Bool) {u : ℂ}
    (hu : u ≠ 0) (hp : large = false → pole ≠ 0) :
    HasDerivAt (poleRatio pole large)
      ((if large then -poleRatio pole large u else poleRatio pole large u) / u) u := by
  cases large with
  | false =>
    change HasDerivAt (fun z : ℂ => z / pole) ((u / pole) / u) u
    apply ((hasDerivAt_id u).div_const pole).congr_deriv
    field_simp [hu, hp rfl]
  | true =>
    change HasDerivAt (fun z : ℂ => pole * z⁻¹) (-(pole / u) / u) u
    apply ((hasDerivAt_inv hu).const_mul pole).congr_deriv
    field_simp

theorem poleRatio_log_deriv_norm (pole : ℂ) (large : Bool) {u : ℂ}
    (hu : u ≠ 0) (hp : large = false → pole ≠ 0) :
    ‖u * deriv (poleRatio pole large) u‖ = ‖poleRatio pole large u‖ := by
  have hd := hasDerivAt_poleRatio pole large hu hp
  have heq : u * deriv (poleRatio pole large) u =
      if large then -poleRatio pole large u else poleRatio pole large u := by
    rw [hd.deriv]
    field_simp
  rw [heq]
  cases large <;> simp

theorem norm_poleRatio_real (pole : ℂ) (large : Bool) {u : ℝ} (hu : 0 < u) :
    ‖poleRatio pole large (u : ℂ)‖ = if large then ‖pole‖ / u else u / ‖pole‖ := by
  cases large <;> simp [poleRatio, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]

/-- The reciprocal of the normalized denominator has uniform correction
and actual logarithmic derivative bounds, without discarding repeated or
zero-displacement poles. Source: 09-subdivision.tex:223–254. -/
theorem poleReciprocalUnit_bounds {q : ℕ} (poles : Fin q → ℂ) (large : Fin q → Bool)
    {u : ℂ} (hu : u ≠ 0) (hp : ∀ k, large k = false → poles k ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 2)
    (hratio : ∀ k, ‖poleRatio (poles k) (large k) u‖ ≤ δ) :
    ‖poleReciprocalUnit poles large u‖ ≤ (2 : ℝ) ^ q ∧
      ‖poleReciprocalUnit poles large u - 1‖ ≤ (q : ℝ) * 2 ^ q * (4 * δ) ∧
      ‖u * deriv (poleReciprocalUnit poles large) u‖ ≤ (q : ℝ) * 2 ^ q * (4 * δ) := by
  have hb (k : Fin q) := reciprocal_correction_bounds (poleRatio (poles k) (large k)) u
    hδ hsmall (hasDerivAt_poleRatio (poles k) (large k) hu (hp k)).differentiableAt
    (hratio k) (by rw [poleRatio_log_deriv_norm _ _ hu (hp k)]; exact hratio k)
  have h := complex_product_correction_bounds Finset.univ
    (fun k z => (1 - poleRatio (poles k) (large k) z)⁻¹) u
    (δ := 4 * δ) (by positivity) (fun k _ => (hb k).1)
    (fun k _ => (hb k).2.2.1) (fun k _ => (hb k).2.2.2.1.trans (by linarith))
    (fun k _ => (hb k).2.2.2.2)
  unfold poleReciprocalUnit
  simpa only [Finset.card_univ, Fintype.card_fin] using h

#print axioms poleRatio_log_deriv_norm
#print axioms poleReciprocalUnit_bounds

end Hilbert16.ScalarSubdivision
