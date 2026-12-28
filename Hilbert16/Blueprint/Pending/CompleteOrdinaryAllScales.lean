import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.InterpolantRealBounds
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.Pending.CompleteInterpolationAllScales
import Hilbert16.Blueprint.Pending.HigherInterpolationAllScales
import Hilbert16.Blueprint.Systems
namespace Hilbert16.Blueprint

/-- Repeat completeOrdinarySourceFamily, replacing its two restricted
calls by higher_interpolation_bounds_all_scales and
complete_interpolation_family_all_scales. The value bound and real-jet
conversion are the same; constants can depend on the fixed scheme.
Source: 04-calculus.tex:34–42,751–786. -/
theorem complete_ordinary_source_family_all_scales {n : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} {S : OrdinaryInterpolationScheme Q}
    {ι : Type} {inputs : OrdinaryInterpolationFamilyInput S ι}
    (U : ControlledOrdinaryInterpolants inputs) (N : ℕ) :
    ∃ V : ControlledFamily ι n b N, ∃ bound : ℝ, 0 < bound ∧
      (∀ i, V.test i = U.completeTest i N) ∧
      ∀ i j a, a ≤ N → ∀ u : ℝ,
        ‖realJet a (fun v => ((V.test i).real_reference v j : ℂ)) u‖ ≤ bound := by
  obtain ⟨K, hK, hbound⟩ := higher_interpolation_bounds_all_scales n b Q
    S.scale S.constant S.scale_positive S.constant_positive
    (by have h := S.pole_margin; nlinarith [Real.pi_pos]) N
  obtain ⟨V, htest, _, _⟩ := complete_interpolation_family_all_scales
    n b Q S ι inputs U N
  refine ⟨V, max S.constant (K * S.radius),
    lt_of_lt_of_le S.constant_positive (le_max_left _ _), htest, ?_⟩
  intro i j a ha u
  rw [htest i]
  change ‖realJet a (fun v => ((U.selected i).test.real_reference v j : ℂ)) u‖ ≤ _
  let I := U.selected i
  have hd : (u : ℂ) ∈ I.test.domain := by
    rw [I.domain]
    simpa [interpolationStrip] using Q.width_positive
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · change ‖(I.test.real_reference u j : ℂ)‖ ≤ _
    rw [← congrFun (I.test.real_agreement u hd) j]
    exact ((norm_le_pi_norm _ j).trans (I.value_bound _ (by
      simpa only [← I.domain] using hd))).trans (le_max_left _ _)
  · rw [I.real_jet_complex_jet j a u]
    exact ((hbound (inputs.datum i) (inputs.bumpScale i) (inputs.bump_positive i)
      (inputs.bump_le i) I a hpos ha j _ hd).trans
      (mul_le_mul_of_nonneg_left (inputs.amplitude_small i).le hK.le)).trans
      (le_max_right _ _)

end Hilbert16.Blueprint
