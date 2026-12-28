import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ContactPowerBounds
import Hilbert16.ScalarSubdivision.ContactProfiles
/-! # Uniform smallness of the complete contact profile tuple -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

/-- One tolerance for the old mixed profiles makes every new contact
tuple small, uniformly over all later positive baselines. The finite
exponent list is the only input to the tolerance besides the requested
size. Source: 09-subdivision.tex:127–146. -/
theorem contactProfiles_uniform_small {a : ℕ} (X : ScalarProfiles a)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (baseline : Space a → ℝ) (hs : ∀ j, X.statePower j ≠ 0)
      (p : Space a) (θ : ℝ), 0 < baseline p → 0 < θ → θ / baseline p ≤ 1 →
      θ / baseline p < δ → ∀ u,
        (∀ j, |X.value p (baseline p + θ) u j| < μ) →
        ‖(appendScalarProfiles (contactClockProfiles baseline)
          (contactMixedProfiles X baseline hs)).value p θ u‖ < δ := by
  obtain ⟨K, hK, hb⟩ := contactMixedProfiles_bound X
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨δ / K, div_pos hδ hKpos, fun baseline hs p θ ht hθ hy hyδ u hX => ?_⟩
  dsimp only [appendScalarProfiles, contactClockProfiles, contactMixedProfiles]
  apply (pi_norm_lt_iff hδ).mpr
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [ScalarProfiles.value, Fin.append_left, Rat.cast_one, Rat.cast_zero,
      Real.rpow_eq_pow, Real.rpow_one, Real.rpow_zero, mul_one]
    have heq : (baseline p)⁻¹ * θ = θ / baseline p := by ring
    rw [heq, Real.norm_eq_abs, abs_of_pos (div_pos hθ ht)]
    exact hyδ
  · simp only [ScalarProfiles.value, Fin.append_right]
    change |(contactMixedProfiles X baseline hs).value p θ u j| < δ
    calc
      _ ≤ K * |X.value p (baseline p + θ) u j| := hb baseline hs p θ ht hθ hy u j
      _ < K * (δ / K) := mul_lt_mul_of_pos_left (hX j) hKpos
      _ = δ := by field_simp

#print axioms contactProfiles_uniform_small

end Hilbert16.ScalarSubdivision
