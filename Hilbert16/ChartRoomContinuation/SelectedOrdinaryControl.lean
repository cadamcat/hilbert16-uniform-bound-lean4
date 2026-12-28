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
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Pending.CompleteInterpolationAllScales
import Hilbert16.Blueprint.Pending.CompleteOrdinaryAllScales
import Hilbert16.Blueprint.Pending.HigherInterpolationAllScales
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationFamily
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.SelectedFormula
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.UniversalInterpolantModulus
/-! # Common controls of the selected ordinary interpolation functions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

private theorem ordinaryTest_eq_of_data {n N : ℕ} {b : Space n} {T T' : OrdinaryTest n b N}
    (domain : T.domain = T'.domain) (value : T.value = T'.value) (start : T.start = T'.start)
    (width : T.halfWidth = T'.halfWidth) (reference : T.real_reference = T'.real_reference) : T = T' := by
  cases T
  cases T'
  simp_all

/-- A fixed amplitude envelope gives a jet modulus and a finite higher-order
bound before selecting the data. Completing the ordinary family keeps the
actual functions and their real references at every order.
Source: `04-calculus.tex:695–712,714–745,751–786`. -/
theorem selectedInterpolation_controls {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}
    (S : OrdinaryInterpolationScheme Q) (amplitudes : VanishingModulus) (N : ℕ) :
    ∃ (modulus : VanishingModulus) (bound : ℝ), 0 < bound ∧ ∀ {ι : Type}
      (I : OrdinaryInterpolationFamilyInput S ι), I.small = amplitudes →
      ∀ (selected : ∀ i, LowerJetInterpolant Q (I.datum i) S.scale (I.bumpScale i) S.constant),
      ∃ (U : ControlledOrdinaryInterpolants I) (V : ControlledFamily ι n b N),
        (∀ i, U.family.test i = (selected i).test) ∧
        (∀ i, V.test i = U.completeTest i N) ∧
        (∀ i, (V.test i).value = (selected i).test.value ∧
          (V.test i).real_reference = (selected i).test.real_reference ∧
          (V.test i).domain = (selected i).test.domain) ∧
        (∀ i j a, 0 < a → a ≤ Q.derivativeOrder → ∀ u : ℝ,
          ‖realJet a (fun v => ((V.test i).real_reference v j : ℂ)) u‖ ≤ modulus.value u) ∧
        ∀ i j a, a ≤ N → ∀ u : ℝ,
          ‖realJet a (fun v => ((V.test i).real_reference v j : ℂ)) u‖ ≤ bound := by
  obtain ⟨modulus, modulusBound⟩ := exists_universal_interpolant_jet_modulus S amplitudes
  have stripScale : S.scale * Q.width ≤ Real.pi / 8 := by linarith [S.pole_margin]
  obtain ⟨K, KPositive, higher⟩ := higher_interpolation_bounds_all_scales n b Q S.scale S.constant
    S.scale_positive S.constant_positive stripScale N
  let bound := max S.constant (K * S.radius)
  refine ⟨modulus, bound, S.constant_positive.trans_le (le_max_left _ _), ?_⟩
  intro ι I small selected
  obtain ⟨U⟩ := Packages.ordinary_interpolation_controlled_family_proof S I
  obtain ⟨V, completed, _, _⟩ := complete_interpolation_family_all_scales n b Q S ι I U N
  have sameTest (i : ι) : U.family.test i = (selected i).test := by
    let J := U.selected i
    let J' := selected i
    have height : |S.scale * (I.datum i).height| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos S.scale_positive]
      have h := (I.height_small i).trans (lt_min_iff.mp S.radius_small).1
      linarith [mul_lt_mul_of_pos_left h S.scale_positive, S.pole_margin, Real.pi_pos]
    have values : J.test.value = J'.test.value :=
      (interpolation_selected_formula (I.datum i) S.scale_positive J height).trans
        (interpolation_selected_formula (I.datum i) S.scale_positive J' height).symm
    have domains : J.test.domain = J'.test.domain := J.domain.trans J'.domain.symm
    have references : J.test.real_reference = J'.test.real_reference := by
      funext u l
      have inStrip : (u : ℂ) ∈ interpolationStrip Q.width := by
        simpa [interpolationStrip] using Q.width_positive
      have eq := congrFun values (u : ℂ)
      rw [J.test.real_agreement u (J.domain.symm ▸ inStrip),
        J'.test.real_agreement u (J'.domain.symm ▸ inStrip)] at eq
      exact Complex.ofReal_injective (congrFun eq l)
    rw [U.actual_test i]
    exact ordinaryTest_eq_of_data domains values (J.start.trans J'.start.symm)
      (J.width.trans J'.width.symm) references
  have sameAtOrder (i : ι) : (V.test i).value = (selected i).test.value ∧
      (V.test i).real_reference = (selected i).test.real_reference ∧
      (V.test i).domain = (selected i).test.domain := by
    rw [completed i]
    simpa only [sameTest i] using U.completeTest_original i N
  refine ⟨U, V, sameTest, completed, sameAtOrder, ?_, ?_⟩
  · intro i j a positive order u
    rw [(sameAtOrder i).2.1]
    apply modulusBound (I.datum i) (I.bumpScale i) (I.bump_positive i) (I.bump_le i)
      (I.height_small i) (I.amplitude_small i) _ (selected i) j a positive order u
    rw [← small]
    exact I.amplitude_bound i
  · intro i j a order u
    rw [(sameAtOrder i).2.1]
    let J := selected i
    have inStrip : (u : ℂ) ∈ interpolationStrip Q.width := by
      simpa [interpolationStrip] using Q.width_positive
    have inDomain : (u : ℂ) ∈ J.test.domain := J.domain.symm ▸ inStrip
    rcases Nat.eq_zero_or_pos a with rfl | positive
    · change ‖(J.test.real_reference u j : ℂ)‖ ≤ bound
      rw [← congrFun (J.test.real_agreement u inDomain) j]
      exact ((norm_le_pi_norm _ j).trans (J.value_bound _ inStrip)).trans (le_max_left _ _)
    · rw [J.real_jet_complex_jet j a u]
      exact ((higher (I.datum i) (I.bumpScale i) (I.bump_positive i) (I.bump_le i)
        J a positive order j _ inDomain).trans
          (mul_le_mul_of_nonneg_left (I.amplitude_small i).le KPositive.le)).trans (le_max_right _ _)

#print axioms selectedInterpolation_controls

end Hilbert16.FramePolynomial.ChartRoomAssembly
