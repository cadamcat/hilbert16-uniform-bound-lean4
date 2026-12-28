import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.InterpolationTests
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagCalculus.TrialInterpolationThresholds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.AdmittedTrials
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CappedBumpInputs
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.SelectedFormula
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.UniversalInterpolantModulus
/-! # A common positive-jet modulus for admitted original trials -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Filter Hilbert16.Blueprint
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The gate depends only on the chosen modulus. The selection of
members may follow the gate, including passing to a tail.
Source: 04-calculus.tex:46–57,695–711,751–786. -/
theorem original_admitted_trials_with_common_modulus_on_samples
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : OrdinaryTaylorControl A R.taylorOrder)
    (first : Fin m) (first_zero : first.val = 0) (room : OrdinaryRoom n b)
    (lower : ℕ) (order : lower + 2 ≤ R.taylorOrder) (derivatives : ℕ)
    (tolerance : OrdinaryInterpolationScheme
      (sourceTrialRequest H room lower order derivatives 1 zero_lt_one) → ℝ)
    (positive : ∀ S, 0 < tolerance S) :
    ∃ S : OrdinaryInterpolationScheme
        (sourceTrialRequest H room lower order derivatives 1 zero_lt_one),
      ∀ μ : VanishingModulus, ∃ modulus : VanishingModulus,
      ∃ W : RateThreshold m,
        (∀ e ∈ W.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        ∀ (pick : ι → ι) (points : ι → ℂ) (signs : ι → Bool) (bands : ι → Fin m)
          (hnonreal : ∀ i, (points i).im ≠ 0)
          (hanchor : ∀ i, (A.test (pick i)).workingAnchor ≤ (points i).re)
          (_small : SampleJetsBound A μ pick points)
          (_hready : ∀ i, W.Ready (A.test (pick i)).path (points i).re)
          (hangular : ∀ i, points i ∈ ((A.test (pick i)).geometry.room (signs i) (bands i)).domain)
          (hsamples : ∀ i,
            (fun j => ((A.test (pick i)).ordinary.real_reference (points i).re j : ℂ)) ∈ room.smaller),
          let data := fun i => originalControlledTrialDatum H room lower order derivatives
            1 zero_lt_one (pick i) (points i) (hnonreal i) (hsamples i)
            (signs i) (bands i) (hangular i)
            ((sub_le_self _ R.backstep_nonnegative).trans (hanchor i))
          ∃ (inputs : OrdinaryInterpolationFamilyInput S ι)
            (U : ControlledOrdinaryInterpolants inputs), inputs.datum = data ∧
            inputs.bumpScale = (fun i => trialBumpScale S (inputs.datum i)) ∧
            (∀ i, interpolationAmplitude (inputs.datum i) (inputs.bumpScale i) < tolerance S) ∧
            (∀ i, interpolationAmplitude (inputs.datum i) (inputs.bumpScale i) ≤
              (trialAmplitudeEnvelope S μ A.angularHeightModulus).value (points i).re) ∧
            (∀ i j a, 0 < a → a ≤ derivatives → ∀ u : ℝ,
              ‖realJet a (fun v => ((U.family.test i).real_reference v j : ℂ)) u‖ ≤
                modulus.value u) ∧
            (∀ (weight : ι → ℝ) (nonnegative : ∀ i, 0 ≤ weight i)
              (V : ControlledOrdinaryInterpolants
                (cappedBumpInterpolationInput inputs weight nonnegative)),
              ∀ i j a, 0 < a → a ≤ derivatives → ∀ u : ℝ,
                ‖realJet a (fun v => ((V.family.test i).real_reference v j : ℂ)) u‖ ≤
                  modulus.value u) ∧
            (∀ i N, OrdinaryTestsJetEquivalentAt lower
              (U.completeTest i N) (A.test (pick i)).ordinary (points i)) ∧
            (∀ N, ∃ V : ControlledFamily ι n b N, ∃ bound : ℝ, 0 < bound ∧
              (∀ i, V.test i = U.completeTest i N) ∧
              ∀ i j a, a ≤ N → ∀ u : ℝ,
                ‖realJet a (fun v => ((V.test i).real_reference v j : ℂ)) u‖ ≤ bound) ∧
            (∀ i (p : ℕ) (M : Fin p → Fin n → ℝ),
              (∀ z, OrdinaryConstraint b M ((A.test (pick i)).ordinary.value z)) →
                ∀ N z, OrdinaryConstraint b M ((U.completeTest i N).value z)) ∧
            ∀ i N, (U.completeTest i N).value =
              canonicalInterpolationValue (inputs.datum i) S.scale (inputs.bumpScale i) := by
  classical
  obtain ⟨S, windows⟩ := original_admitted_trials_with_small_amplitude_on_samples
    A H first first_zero room lower order derivatives tolerance positive
  refine ⟨S, fun μ => ?_⟩
  obtain ⟨W, shapes, lift⟩ := windows μ
  let amplitudes := trialAmplitudeEnvelope S μ A.angularHeightModulus
  obtain ⟨modulus, modulusBound⟩ := exists_universal_interpolant_jet_modulus S amplitudes
  refine ⟨modulus, W, shapes, ?_⟩
  intro pick points signs bands hnonreal hanchor sampled hready hangular hsamples
  dsimp only
  obtain ⟨inputs, U, data, adaptive, small, equivalent, complete, constraints, formula⟩ :=
    lift pick points signs bands hnonreal hanchor sampled hready hangular hsamples
  have sourceJets : ∀ i a, 0 < a →
      a ≤ (sourceTrialRequest H room lower order derivatives 1 zero_lt_one).matchOrder →
      ‖(inputs.datum i).jet a‖ ≤ μ.value (inputs.datum i).anchor := by
    intro i a ha horder
    rw [data]
    change ‖(A.test (pick i)).ordinary.sourceJet a (points i).re‖ ≤ μ.value (points i).re
    apply (pi_norm_le_iff_of_nonneg (μ.nonnegative _)).mpr
    intro j
    have h := sampled i j a ha horder
    rw [← (A.test (pick i)).ordinary.sourceJet_complex a (points i).re j] at h
    simpa using h
  have sourceHeights : ∀ i, |(inputs.datum i).height| ≤
      A.angularHeightModulus.value (inputs.datum i).anchor := by
    intro i
    rw [data]
    exact A.angular_height_bound (pick i) (signs i) (bands i) (hangular i)
  have commonAmplitude (i : ι) :
      interpolationAmplitude (inputs.datum i) (inputs.bumpScale i) ≤
        amplitudes.value (inputs.datum i).anchor := by
    rw [adaptive]
    exact interpolationAmplitude_le_envelope S (inputs.datum i) μ
      A.angularHeightModulus (sourceJets i) (sourceHeights i)
  refine ⟨inputs, U, data, adaptive, small, ?_, ?_, ?_, equivalent, complete, constraints, formula⟩
  · intro i
    have anchor : (inputs.datum i).anchor = (points i).re := by
      rw [data]
      rfl
    have h := commonAmplitude i
    rw [anchor] at h
    exact h
  · intro i j a ha horder u
    rw [U.actual_test i]
    exact modulusBound (inputs.datum i) (inputs.bumpScale i)
      (inputs.bump_positive i) (inputs.bump_le i) (inputs.height_small i)
      (inputs.amplitude_small i) (commonAmplitude i) (U.selected i) j a ha horder u
  · intro weight nonnegative V i j a ha horder u
    let capped := cappedBumpInterpolationInput inputs weight nonnegative
    have amplitude : interpolationAmplitude (capped.datum i) (capped.bumpScale i) ≤
        amplitudes.value (capped.datum i).anchor :=
      (cappedBumpInterpolationInput_amplitude_le inputs weight nonnegative i).trans
        (commonAmplitude i)
    rw [V.actual_test i]
    exact modulusBound (capped.datum i) (capped.bumpScale i)
      (capped.bump_positive i) (capped.bump_le i) (capped.height_small i)
      (capped.amplitude_small i) amplitude (V.selected i) j a ha horder u

/-- Choose one positive-jet modulus for each fixed window before the samples. It bounds the same
selected ordinary interpolants and every later decrease of their bump scales,
while retaining all original interpolation and affine-constraint conclusions.
Source: 04-calculus.tex:46–57,704–711,751–786. -/
theorem original_admitted_trials_with_common_modulus
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : OrdinaryTaylorControl A R.taylorOrder)
    (first : Fin m) (first_zero : first.val = 0) (room : OrdinaryRoom n b)
    (lower : ℕ) (order : lower + 2 ≤ R.taylorOrder) (derivatives : ℕ)
    (tolerance : OrdinaryInterpolationScheme
      (sourceTrialRequest H room lower order derivatives 1 zero_lt_one) → ℝ)
    (positive : ∀ S, 0 < tolerance S) :
    ∃ S : OrdinaryInterpolationScheme
        (sourceTrialRequest H room lower order derivatives 1 zero_lt_one),
      ∀ L : ℝ, ∃ modulus : VanishingModulus,
      ∃ W : RateThreshold m,
        (∀ e ∈ W.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        ∀ (points : ι → ℂ) (signs : ι → Bool) (bands : ι → Fin m)
          (hnonreal : ∀ i, (points i).im ≠ 0)
          (hanchor : ∀ i, (A.test i).workingAnchor ≤ (points i).re)
          (_hwindow : ∀ i, |(points i).re - (A.test i).path.anchor| ≤ L)
          (_hready : ∀ i, W.Ready (A.test i).path (points i).re)
          (hangular : ∀ i, points i ∈ ((A.test i).geometry.room (signs i) (bands i)).domain)
          (hsamples : ∀ i,
            (fun j => ((A.test i).ordinary.real_reference (points i).re j : ℂ)) ∈ room.smaller),
          let data := fun i => originalControlledTrialDatum H room lower order derivatives
            1 zero_lt_one i (points i) (hnonreal i) (hsamples i)
            (signs i) (bands i) (hangular i)
            ((sub_le_self _ R.backstep_nonnegative).trans (hanchor i))
          ∃ (inputs : OrdinaryInterpolationFamilyInput S ι)
            (U : ControlledOrdinaryInterpolants inputs), inputs.datum = data ∧
            inputs.bumpScale = (fun i => trialBumpScale S (inputs.datum i)) ∧
            (∀ i, interpolationAmplitude (inputs.datum i) (inputs.bumpScale i) < tolerance S) ∧
            (∀ i, interpolationAmplitude (inputs.datum i) (inputs.bumpScale i) ≤
              (trialAmplitudeEnvelope S (H.smallJets L) A.angularHeightModulus).value (points i).re) ∧
            (∀ i j a, 0 < a → a ≤ derivatives → ∀ u : ℝ,
              ‖realJet a (fun v => ((U.family.test i).real_reference v j : ℂ)) u‖ ≤
                modulus.value u) ∧
            (∀ (weight : ι → ℝ) (nonnegative : ∀ i, 0 ≤ weight i)
              (V : ControlledOrdinaryInterpolants
                (cappedBumpInterpolationInput inputs weight nonnegative)),
              ∀ i j a, 0 < a → a ≤ derivatives → ∀ u : ℝ,
                ‖realJet a (fun v => ((V.family.test i).real_reference v j : ℂ)) u‖ ≤
                  modulus.value u) ∧
            (∀ i N, OrdinaryTestsJetEquivalentAt lower
              (U.completeTest i N) (A.test i).ordinary (points i)) ∧
            (∀ N, ∃ V : ControlledFamily ι n b N, ∃ bound : ℝ, 0 < bound ∧
              (∀ i, V.test i = U.completeTest i N) ∧
              ∀ i j a, a ≤ N → ∀ u : ℝ,
                ‖realJet a (fun v => ((V.test i).real_reference v j : ℂ)) u‖ ≤ bound) ∧
            (∀ i (p : ℕ) (M : Fin p → Fin n → ℝ),
              (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
                ∀ N z, OrdinaryConstraint b M ((U.completeTest i N).value z)) ∧
            ∀ i N, (U.completeTest i N).value =
              canonicalInterpolationValue (inputs.datum i) S.scale (inputs.bumpScale i) := by
  obtain ⟨S, select⟩ := original_admitted_trials_with_common_modulus_on_samples
    A H first first_zero room lower order derivatives tolerance positive
  refine ⟨S, fun L => ?_⟩
  obtain ⟨modulus, W, shapes, lift⟩ := select (H.smallJets L)
  refine ⟨modulus, W, shapes, ?_⟩
  intro points signs bands nonreal after window
  exact lift id points signs bands nonreal after
    (sampleJetsBound_of_window A H first first_zero L points after window)

end Hilbert16.InversePackets.DatumEstimates
