import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Derivatives of controlled interpolants on their strip -/

noncomputable section

namespace Hilbert16.Blueprint

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

/- Proof sketch. Fix `i` and `z` with `z ∈ (U.selected i).test.domain`, which is
`interpolationStrip Q.width` (`(U.selected i).domain`). The value is analytic at `z`
(`holomorphic`, open domain), so `deriv (fun w => value w) z j = deriv (fun w => value w j) z`
(`deriv_pi` with `differentiableAt_pi`), and `complexPathJet 1 f = deriv f` (`Function.iterate_one`).
`(U.selected i).derivative_bound 1 one_pos (by omega) j z hz` bounds each coordinate by
`S.constant * interpolationAmplitude (inputs.datum i) (inputs.bumpScale i)`, and
`inputs.amplitude_small i` with `S.constant_positive` bounds that by `S.constant * S.radius`.
Conclude with `pi_norm_le_iff_of_nonneg`.
source: 04-calculus.tex:751–786 (the full-strip derivative bounds of the interpolants).
constants: `S.constant * S.radius`. -/
/-- The selected interpolants of a controlled interpolation family have one common derivative bound on
their whole strip. Source: 04-calculus.tex:751–786. -/
theorem ControlledOrdinaryInterpolants.deriv_le {S : OrdinaryInterpolationScheme Q} {ι : Type}
    {inputs : OrdinaryInterpolationFamilyInput S ι} (U : ControlledOrdinaryInterpolants inputs)
    (i : ι) (z : ℂ) (hz : z ∈ (U.selected i).test.domain) :
    ‖deriv (U.selected i).test.value z‖ ≤ S.constant * S.radius := by
  have hstrip : z ∈ interpolationStrip Q.width := by
    rw [← (U.selected i).domain]
    exact hz
  have hdiff : DifferentiableAt ℂ (U.selected i).test.value z :=
    ((U.selected i).test.holomorphic z hz).differentiableAt
  have hcoord : ∀ j, ‖(deriv (U.selected i).test.value z) j‖ ≤ S.constant * S.radius := by
    intro j
    have hj : deriv (fun w => (U.selected i).test.value w j) z =
        (deriv (U.selected i).test.value z) j :=
      ((hasDerivAt_pi.mp hdiff.hasDerivAt) j).deriv
    have h1 := (U.selected i).derivative_bound 1 (by norm_num) (by omega) j z hstrip
    have h2 : complexPathJet 1 (fun w => (U.selected i).test.value w j) z =
        deriv (fun w => (U.selected i).test.value w j) z := rfl
    rw [h2, hj] at h1
    exact h1.trans
      (mul_le_mul_of_nonneg_left (inputs.amplitude_small i).le S.constant_positive.le)
  exact (pi_norm_le_iff_of_nonneg (mul_pos S.constant_positive S.radius_positive).le).mpr hcoord

end Hilbert16.Blueprint
