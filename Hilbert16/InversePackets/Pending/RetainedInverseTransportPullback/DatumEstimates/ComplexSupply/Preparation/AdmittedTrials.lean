import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.CompleteOrdinarySources
import Hilbert16.Blueprint.FlagCalculus.CompleteOriginalTrials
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
import Hilbert16.ImplicitRoots.InterpolationFamily
import Hilbert16.ImplicitRoots.InterpolationScheme
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.SelectedConstraints
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FarStart
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.SelectedFormula
/-! # Complete ordinary interpolants through admitted original samples -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A common modulus on just the selected real columns. The member
indices may repeat. Source: 04-calculus.tex:46–57,695–711,751–786. -/
def SampleJetsBound {R : PacketRequest m n k b} {ι κ : Type}
    (A : ControlledPacketTests F b R ι) (μ : VanishingModulus)
    (pick : κ → ι) (points : κ → ℂ) : Prop :=
  ∀ i j a, 0 < a → a ≤ R.taylorOrder →
    ‖realJet a (fun v => ((A.test (pick i)).ordinary.real_reference v j : ℂ)) (points i).re‖ ≤
      μ.value (points i).re

theorem sampleJetsBound_of_window {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : OrdinaryTaylorControl A R.taylorOrder)
    (first : Fin m) (first_zero : first.val = 0) (L : ℝ) (points : ι → ℂ)
    (after : ∀ i, (A.test i).workingAnchor ≤ (points i).re)
    (window : ∀ i, |(points i).re - (A.test i).path.anchor| ≤ L) :
    SampleJetsBound A (H.smallJets L) id points := by
  intro i j a hp ha
  have inside := (A.test i).root_ray_of_anchor_le first first_zero true (after i)
  exact H.positive_jet_small L i j a hp ha _ ((A.test i).room_ordinary_range inside).1
    ((sub_le_self _ R.backstep_nonnegative).trans (after i)) (window i)

/-- The gate depends only on the chosen modulus. The selection of
members may follow the gate, including passing to a tail.
Source: 04-calculus.tex:46–57,695–711,751–786. -/
theorem original_admitted_trials_with_small_amplitude_on_samples
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : OrdinaryTaylorControl A R.taylorOrder)
    (first : Fin m) (first_zero : first.val = 0) (room : OrdinaryRoom n b)
    (lower : ℕ) (order : lower + 2 ≤ R.taylorOrder) (derivatives : ℕ)
    (tolerance : OrdinaryInterpolationScheme
      (sourceTrialRequest H room lower order derivatives 1 zero_lt_one) → ℝ)
    (positive : ∀ S, 0 < tolerance S) :
    ∃ S : OrdinaryInterpolationScheme
        (sourceTrialRequest H room lower order derivatives 1 zero_lt_one),
      ∀ μ : VanishingModulus, ∃ W : RateThreshold m,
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
  obtain ⟨S⟩ := Packages.ordinary_fixed_jet_interpolation_proof
    (sourceTrialRequest H room lower order derivatives 1 zero_lt_one)
  refine ⟨S, fun μ => ?_⟩
  obtain ⟨start, hstart⟩ :=
    trialInterpolation_far_threshold S μ A.angularHeightModulus
  obtain ⟨smallStart, hsmallStart⟩ := eventually_atTop.mp
    ((trialAmplitudeEnvelope S μ A.angularHeightModulus).tends_zero.eventually
      (gt_mem_nhds (positive S)))
  obtain ⟨W, hW, hafter⟩ := far_start_threshold A first (max start smallStart)
  refine ⟨W, hW, ?_⟩
  intro pick points signs bands hnonreal hanchor sampled hready hangular hsamples
  dsimp only
  have hforward (i : ι) : (A.test (pick i)).workingAnchor - R.backstep ≤ (points i).re :=
    (sub_le_self _ R.backstep_nonnegative).trans (hanchor i)
  let data := fun i => originalControlledTrialDatum H room lower order derivatives
    1 zero_lt_one (pick i) (points i) (hnonreal i) (hsamples i)
    (signs i) (bands i) (hangular i) (hforward i)
  have hreal (i : ι) : ((points i).re : ℂ) ∈ (A.test (pick i)).ordinary.domain := by
    have hs : ((A.test (pick i)).geometry.room true first).start < (points i).re := by
      rw [(A.test (pick i)).geometry.common_start, (A.test (pick i)).geometry_backstep]
      have hb := R.backstep_positive
      linarith [hanchor i]
    exact ((A.test (pick i)).room_ordinary_range ((A.test (pick i)).geometry.root_ray first first_zero true _ hs)).1
  have hjets : ∀ i a, 0 < a →
      a ≤ (sourceTrialRequest H room lower order derivatives 1 zero_lt_one).matchOrder →
      ‖(data i).jet a‖ ≤ μ.value (data i).anchor := by
    intro i a ha horder
    change ‖(A.test (pick i)).ordinary.sourceJet a (points i).re‖ ≤ μ.value (points i).re
    apply (pi_norm_le_iff_of_nonneg (μ.nonnegative _)).mpr
    intro j
    have h := sampled i j a ha horder
    rw [← (A.test (pick i)).ordinary.sourceJet_complex a (points i).re j] at h
    simpa using h
  have hheights : ∀ i, |(data i).height| ≤ A.angularHeightModulus.value (data i).anchor :=
    fun i => A.angular_height_bound (pick i) (signs i) (bands i) (hangular i)
  obtain ⟨inputs, hdata, hbump⟩ := hstart ι data hjets hheights
    (fun i => (le_max_left _ _).trans (hafter (pick i) (points i).re (hanchor i) (hready i)))
  obtain ⟨U⟩ := Packages.ordinary_interpolation_controlled_family_proof S inputs
  have hmetadata : ∀ i, (inputs.datum i).anchor = (points i).re ∧
      (inputs.datum i).height = (points i).im ∧
      (inputs.datum i).target = (A.test (pick i)).ordinary.value (points i) := by
    intro i
    rw [hdata]
    exact ⟨rfl, rfl, rfl⟩
  have hsource : ∀ i a j, ((inputs.datum i).jet a j : ℂ) =
      realJet a (fun u => ((A.test (pick i)).ordinary.real_reference u j : ℂ)) (points i).re := by
    intro i a j
    rw [hdata]
    exact (A.test (pick i)).ordinary.sourceJet_complex a (points i).re j
  have hadaptive : inputs.bumpScale = fun i => trialBumpScale S (inputs.datum i) := by
    rw [hdata]; exact hbump
  have hamplitude : ∀ i,
      interpolationAmplitude (inputs.datum i) (inputs.bumpScale i) < tolerance S := by
    intro i
    rw [hadaptive]
    apply (interpolationAmplitude_le_envelope S (inputs.datum i) μ
      A.angularHeightModulus (by rw [hdata]; exact hjets i)
        (by rw [hdata]; exact hheights i)).trans_lt
    apply hsmallStart
    change smallStart ≤ (inputs.datum i).anchor
    rw [hdata]
    exact (le_max_right _ _).trans (hafter (pick i) (points i).re (hanchor i) (hready i))
  refine ⟨inputs, U, hdata, hadaptive, hamplitude, ?_, ?_, ?_, ?_⟩
  · exact fun i N => U.original_equivalent_at_every_order
      (fun j => (A.test (pick j)).ordinary) points hmetadata hsource i N
  · exact fun N => completeOrdinarySourceFamily
      (sourceTrialScheme_unit_scale H room lower order derivatives S) U N
  · intro i p M hpath N z
    change OrdinaryConstraint b M ((U.selected i).test.value z)
    have hh : |(inputs.datum i).height| < 1 :=
      (inputs.height_small i).trans (lt_min_iff.mp S.radius_small).2
    have hheight : |S.scale * (inputs.datum i).height| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos S.scale_positive]
      have hp := S.pole_margin
      change 2 * S.scale * 1 < Real.pi / 4 at hp
      nlinarith [mul_le_mul_of_nonneg_left hh.le S.scale_positive.le, Real.pi_pos]
    rw [hdata] at hheight
    change |S.scale * (points i).im| < Real.pi / 2 at hheight
    have hretain : ∀ J : LowerJetInterpolant _ (inputs.datum i) S.scale
        (inputs.bumpScale i) S.constant, OrdinaryConstraint b M (J.test.value z) := by
      rw [hdata]
      intro J
      exact originalSelectedTrialInterpolant_constraints _ (A.test (pick i)).ordinary (points i)
        _ _ _ (hreal i) S.scale_positive J hheight p M hpath z
    exact hretain (U.selected i)
  · intro i N
    change (U.selected i).test.value = _
    apply interpolation_selected_formula _ S.scale_positive (U.selected i)
    have hh : |(inputs.datum i).height| < 1 :=
      (inputs.height_small i).trans (lt_min_iff.mp S.radius_small).2
    rw [abs_mul, abs_of_pos S.scale_positive]
    have hp := S.pole_margin
    change 2 * S.scale * 1 < Real.pi / 4 at hp
    nlinarith [mul_le_mul_of_nonneg_left hh.le S.scale_positive.le, Real.pi_pos]

/-- Choose the adaptive bump scales explicitly and make their full-strip
amplitudes smaller than any positive scheme-dependent tolerance. The rate
threshold is fixed before the samples; all the original lower-jet, completion
and affine-constraint conclusions use the same selected functions.
Source: 04-calculus.tex:46–57,702–711,751–786. -/
theorem original_admitted_trials_with_small_amplitude
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : OrdinaryTaylorControl A R.taylorOrder)
    (first : Fin m) (first_zero : first.val = 0) (room : OrdinaryRoom n b)
    (lower : ℕ) (order : lower + 2 ≤ R.taylorOrder) (derivatives : ℕ)
    (tolerance : OrdinaryInterpolationScheme
      (sourceTrialRequest H room lower order derivatives 1 zero_lt_one) → ℝ)
    (positive : ∀ S, 0 < tolerance S) :
    ∃ S : OrdinaryInterpolationScheme
        (sourceTrialRequest H room lower order derivatives 1 zero_lt_one),
      ∀ L : ℝ, ∃ W : RateThreshold m,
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
  obtain ⟨S, select⟩ := original_admitted_trials_with_small_amplitude_on_samples
    A H first first_zero room lower order derivatives tolerance positive
  refine ⟨S, fun L => ?_⟩
  obtain ⟨W, shapes, lift⟩ := select (H.smallJets L)
  refine ⟨W, shapes, ?_⟩
  intro points signs bands nonreal after window
  exact lift id points signs bands nonreal after
    (sampleJetsBound_of_window A H first first_zero L points after window)

/-- Choose the scheme and rate threshold before the samples. Only the old
real reference at each sample must lie in the chosen smaller ordinary room.
The exact original interpolation data are retained, and the same selected
ordinary functions keep the old targets and identifying jets at every order,
preserve every real affine constraint of each original ordinary path, and
retain the explicit common scalar formula at every completion order.
Source: 03-separation.tex:91–112; 04-calculus.tex:695–745,751–786,847–855. -/
theorem original_admitted_trials_at_threshold
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : OrdinaryTaylorControl A R.taylorOrder)
    (first : Fin m) (first_zero : first.val = 0) (room : OrdinaryRoom n b)
    (lower : ℕ) (order : lower + 2 ≤ R.taylorOrder) (derivatives : ℕ) :
    ∃ S : OrdinaryInterpolationScheme
        (sourceTrialRequest H room lower order derivatives 1 zero_lt_one),
      ∀ L : ℝ, ∃ W : RateThreshold m,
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
  obtain ⟨S, windows⟩ := original_admitted_trials_with_small_amplitude
    A H first first_zero room lower order derivatives (fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨S, fun L => ?_⟩
  obtain ⟨W, hW, lift⟩ := windows L
  refine ⟨W, hW, ?_⟩
  intro points signs bands hnonreal hanchor hwindow hready hangular hsamples
  obtain ⟨inputs, U, hdata, _, _, hequiv, hcomplete, hconstraints, hformula⟩ :=
    lift points signs bands hnonreal hanchor hwindow hready hangular hsamples
  exact ⟨inputs, U, hdata, hequiv, hcomplete, hconstraints, hformula⟩

end Hilbert16.InversePackets.DatumEstimates
