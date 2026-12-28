import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationFamily
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.SelectedFormula
/-! # A common jet modulus before selecting ordinary trial data -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

/-- A fixed vanishing envelope for interpolation amplitudes determines one
modulus for every admissible datum and bump scale. Canonical scalar formulas
identify any selected interpolant with its member of the universal family.
The modulus is chosen before these data and before any later family.
Source: 04-calculus.tex:715–745,751–786. -/
theorem exists_universal_interpolant_jet_modulus (S : OrdinaryInterpolationScheme Q)
    (amplitudes : VanishingModulus) :
    ∃ modulus : VanishingModulus,
      ∀ (D : OrdinaryInterpolationDatum Q) (c₀ : ℝ),
        0 < c₀ → c₀ ≤ S.scale → |D.height| < S.radius →
        interpolationAmplitude D c₀ < S.radius →
        interpolationAmplitude D c₀ ≤ amplitudes.value D.anchor →
        ∀ (I : LowerJetInterpolant Q D S.scale c₀ S.constant)
          (j : Fin n) (a : ℕ), 0 < a → a ≤ Q.derivativeOrder → ∀ u : ℝ,
          ‖realJet a (fun v => (I.test.real_reference v j : ℂ)) u‖ ≤ modulus.value u := by
  classical
  let Index := {p : OrdinaryInterpolationDatum Q × ℝ //
    0 < p.2 ∧ p.2 ≤ S.scale ∧ |p.1.height| < S.radius ∧
      interpolationAmplitude p.1 p.2 < S.radius ∧
      interpolationAmplitude p.1 p.2 ≤ amplitudes.value p.1.anchor}
  let inputs : OrdinaryInterpolationFamilyInput S Index := {
    datum := fun p => p.val.1
    bumpScale := fun p => p.val.2
    bump_positive := fun p => p.property.1
    bump_le := fun p => p.property.2.1
    height_small := fun p => p.property.2.2.1
    amplitude_small := fun p => p.property.2.2.2.1
    small := amplitudes
    amplitude_bound := fun p => p.property.2.2.2.2
  }
  obtain ⟨U⟩ := Packages.ordinary_interpolation_controlled_family_proof S inputs
  let modulus : VanishingModulus := {
    value := U.family.smallJetModulus
    nonnegative := U.family.modulus_nonnegative
    tends_zero := U.family.modulus_zero
  }
  refine ⟨modulus, ?_⟩
  intro D c₀ positive scale height small common I j a positiveA order u
  let index : Index := ⟨⟨D, c₀⟩, positive, scale, height, small, common⟩
  have heightMargin : |S.scale * D.height| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos S.scale_positive]
    have hr := lt_of_lt_of_le S.radius_small (min_le_left _ _)
    have hw := Q.width_positive
    have hp := S.pole_margin
    have product := mul_lt_mul_of_pos_left height S.scale_positive
    nlinarith [mul_lt_mul_of_pos_left hr S.scale_positive, Real.pi_pos]
  have sameValue : I.test.value = (U.selected index).test.value := by
    exact (interpolation_selected_formula D S.scale_positive I heightMargin).trans
      (interpolation_selected_formula D S.scale_positive (U.selected index) heightMargin).symm
  have realDomain (v : ℝ) : (v : ℂ) ∈ I.test.domain := by
    rw [I.domain]
    simpa [interpolationStrip] using Q.width_positive
  have selectedDomain (v : ℝ) : (v : ℂ) ∈ (U.selected index).test.domain := by
    rw [(U.selected index).domain]
    simpa [interpolationStrip] using Q.width_positive
  have sameReference : I.test.real_reference = (U.family.test index).real_reference := by
    rw [U.actual_test index]
    funext v l
    apply Complex.ofReal_injective
    have equal := congrArg (fun f => f (v : ℂ)) sameValue
    rw [I.test.real_agreement v (realDomain v),
      (U.selected index).test.real_agreement v (selectedDomain v)] at equal
    exact congrFun equal l
  rw [sameReference]
  exact U.family.jet_bound index j a positiveA order u (by
    rw [U.actual_test index]
    exact selectedDomain u)

end Hilbert16.InversePackets.DatumEstimates
