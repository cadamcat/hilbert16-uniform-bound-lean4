import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.InterpolationTests
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagCalculus.TrialInterpolationThresholds
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.CompactRange
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.EntireFreePath
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.InterpolantPath
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.SamePathLocal
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.StripBackgrounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.AdmittedTrialModulus
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.AdmittedTrials
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CappedBumpInputs
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.InterpolationReady
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.SelectedFormula
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartBackgroundDefect
/-! # Selected chart paths retaining their original interpolation certificate -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected ordinary functions retain the original samples, source jets,
adaptive scales, completions and affine equations simultaneously.
Source: 04-calculus.tex:695–745,751–786. -/
structure OriginalSelectedCertificate {Q : OrdinaryInterpolationRequest n b}
    (S : OrdinaryInterpolationScheme Q) {ι : Type} {N : ℕ}
    (old : ι → OrdinaryTest n b N) (inputs : OrdinaryInterpolationFamilyInput S ι)
    (U : ControlledOrdinaryInterpolants inputs) (points : ι → ℂ) : Prop where
  anchor : ∀ i, (inputs.datum i).anchor = (points i).re
  height : ∀ i, (inputs.datum i).height = (points i).im
  sourceJets : ∀ i a, (inputs.datum i).jet a = (old i).sourceJet a (points i).re
  target : ∀ i, (inputs.datum i).target = (old i).value (points i)
  adaptive : inputs.bumpScale = fun i => trialBumpScale S (inputs.datum i)
  amplitude_bound : ∃ modulus : VanishingModulus, ∀ i,
    interpolationAmplitude (inputs.datum i) (inputs.bumpScale i) ≤ modulus.value (points i).re
  equivalent : ∀ i N, OrdinaryTestsJetEquivalentAt Q.lowerOrder
    (U.completeTest i N) (old i) (points i)
  complete : ∀ N, ∃ V : ControlledFamily ι n b N, ∃ bound : ℝ, 0 < bound ∧
    (∀ i, V.test i = U.completeTest i N) ∧
    ∀ i j a, a ≤ N → ∀ u : ℝ,
      ‖realJet a (fun v => ((V.test i).real_reference v j : ℂ)) u‖ ≤ bound
  constraints : ∀ i (p : ℕ) (M : Fin p → Fin n → ℝ),
    (∀ z, OrdinaryConstraint b M ((old i).value z)) →
      ∀ N z, OrdinaryConstraint b M ((U.completeTest i N).value z)
  formula : ∀ i N, (U.completeTest i N).value =
    canonicalInterpolationValue (inputs.datum i) S.scale (inputs.bumpScale i)

/-- The same adaptive interpolants have a vanishing first-derivative
bound on their entire common strip, at each completed order.
Source: 04-calculus.tex:751–786. -/
theorem OriginalSelectedCertificate.strip_derivative_control {Q : OrdinaryInterpolationRequest n b}
    {S : OrdinaryInterpolationScheme Q} {ι : Type} {N : ℕ}
    {old : ι → OrdinaryTest n b N} {inputs : OrdinaryInterpolationFamilyInput S ι}
    {U : ControlledOrdinaryInterpolants inputs} {points : ι → ℂ}
    (certificate : OriginalSelectedCertificate S old inputs U points) :
    ∃ modulus : VanishingModulus, ∀ i M z, z ∈ interpolationStrip Q.width →
      z ∈ (U.completeTest i M).domain ∧
      ‖deriv (U.completeTest i M).value z‖ ≤ modulus.value (points i).re := by
  obtain ⟨amplitude, bound⟩ := certificate.amplitude_bound
  let modulus : VanishingModulus := {
    value := fun u => S.constant * amplitude.value u
    nonnegative := fun u => mul_nonneg S.constant_positive.le (amplitude.nonnegative u)
    tends_zero := by simpa only [mul_zero] using amplitude.tends_zero.const_mul S.constant }
  refine ⟨modulus, ?_⟩
  intro i M z hz
  have domain : z ∈ (U.completeTest i M).domain := (U.selected i).domain.symm ▸ hz
  have hd := ((U.completeTest i M).holomorphic z domain).differentiableAt.hasDerivAt
  refine ⟨domain, (pi_norm_le_iff_of_nonneg (modulus.nonnegative _)).2 ?_⟩
  intro j
  have hproj :=
    ((ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt z hd).deriv
  change deriv (fun w => (U.completeTest i M).value w j) z = deriv (U.completeTest i M).value z j at hproj
  rw [← hproj]
  have jet := (U.selected i).derivative_bound 1 Nat.one_pos (Nat.succ_le_succ (Nat.zero_le _)) j z hz
  have hjet : ‖deriv (fun w => (U.selected i).test.value w j) z‖ ≤
      S.constant * interpolationAmplitude (inputs.datum i) (inputs.bumpScale i) := by
    simpa only [complexPathJet, Function.iterate_one] using jet
  change ‖deriv (fun w => (U.selected i).test.value w j) z‖ ≤ _
  exact hjet.trans (mul_le_mul_of_nonneg_left (bound i) S.constant_positive.le)

/-- Construct the selected ordinary functions, their entire free paths and
chart determinations together. For each modulus on the selected source jets,
one output modulus is chosen before reindexing and bounds the same functions and every decrease of their bump scales.
The compact range, background controls, local atom continuations and the
original interpolation certificate are retained.
Source: 02-flags.tex:288–364; 04-calculus.tex:695–794. -/
theorem chartFramePacket_selected_paths_with_certificate_of_taylor_order {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
    {V : Set (Space k)} (P : ChartFramePacket A word E V)
    (Q : PacketRequest m n k b)
    (enoughTaylor : P.data.coherenceOrder + 2 ≤ (P.data.plan Q).working.taylorOrder)
    (ι : Type) (B : ControlledPacketTests F b (P.data.plan Q).working ι)
    (eval : ∀ i, PacketEvaluation P.core (B.test i))
    (taylor : OrdinaryTaylorControl B (P.data.plan Q).working.taylorOrder)
    (atoms : List (PacketAtom P.core)) (T : PacketRequest m n k b) :
    ∃ compactRange : Set (ComplexSpace n), IsCompact compactRange ∧
      compactRange ⊆ E.domain ∧ compactRange ⊆ (P.data.plan T).working.ordinary.larger ∧
    ∃ bounds : ℕ → ℝ, (∀ J, 0 < bounds J) ∧
    ∃ S : OrdinaryInterpolationScheme
        (sourceTrialRequest taylor (P.data.plan T).working.ordinary P.data.coherenceOrder
          enoughTaylor
          (P.data.plan T).working.jetOrder 1 zero_lt_one),
      ∀ μ : VanishingModulus, ∃ modulus : VanishingModulus,
      ∃ W : RateThreshold m,
        (∀ e ∈ W.comparisons, ∃ t ∈ B.threshold.comparisons, e.1 = t.1) ∧
        ∀ (pick : ι → ι) (points : ι → ℂ),
          (∀ i, (B.test (pick i)).workingAnchor ≤ (points i).re) →
          SampleJetsBound B μ pick points →
          (∀ i, W.Ready (B.test (pick i)).path (points i).re) →
          (∀ i, points i ∈ (B.test (pick i)).ordinary.domain ∧ points i ∈ (B.test (pick i)).path.domain) →
          (∀ i c, c ∈ atoms → points i ∈ c.domain (eval (pick i))) →
          (∀ i, (points i).im ≠ 0) →
          (∀ i, ∃ sign band, points i ∈ ((B.test (pick i)).geometry.room sign band).domain) →
          (∀ i, (fun j => ((B.test (pick i)).ordinary.real_reference (points i).re j : ℂ)) ∈
            (P.data.plan T).working.ordinary.smaller) →
          ∃ (inputs : OrdinaryInterpolationFamilyInput S ι)
            (U : ControlledOrdinaryInterpolants inputs) (paths : ι → FreePath F)
            (determination : ∀ i, ℕ → Bool → Fin m → BandDetermination (paths i)),
            OriginalSelectedCertificate S (fun i => (B.test (pick i)).ordinary) inputs U points ∧
            (∀ i j a, 0 < a → a ≤ (P.data.plan T).working.jetOrder → ∀ u : ℝ,
              ‖realJet a (fun v => ((U.family.test i).real_reference v j : ℂ)) u‖ ≤
                modulus.value u) ∧
            (∀ (weight : ι → ℝ) (nonnegative : ∀ i, 0 ≤ weight i)
              (V : ControlledOrdinaryInterpolants
                (cappedBumpInterpolationInput inputs weight nonnegative)),
              ∀ i j a, 0 < a → a ≤ (P.data.plan T).working.jetOrder → ∀ u : ℝ,
                ‖realJet a (fun v => ((V.family.test i).real_reference v j : ℂ)) u‖ ≤
                  modulus.value u) ∧
            (∀ i N sign band, (determination i N sign band).domain = interpolationStrip 1 ∧
              points i ∈ (determination i N sign band).domain ∧
              ∀ z, (determination i N sign band).background z =
                E.background ((U.completeTest i N).value z)) ∧
            (∀ i N z, z ∈ interpolationStrip 1 →
              (U.completeTest i N).value z ∈ compactRange) ∧
            (∀ i, (paths i).domain = Set.univ ∧
              (paths i).start = (B.test (pick i)).path.start ∧
              (paths i).anchor = (B.test (pick i)).path.anchor ∧
              (paths i).freeLog = (B.test (pick i)).path.freeLog ∧
              (paths i).uncappedAnchor = (B.test (pick i)).path.uncappedAnchor ∧
              (paths i).smallestNode = (B.test (pick i)).path.smallestNode ∧
              (∀ l u, (paths i).referenceLog (F.freeNode l) u =
                (B.test (pick i)).path.referenceLog (F.freeNode l) u) ∧
              FollowsFreeRules (paths i) ∧
              ∀ N u, (B.test (pick i)).path.start < u → ∀ l,
                ((paths i).referenceBackground u l : ℂ) =
                  E.background ((U.completeTest i N).value u) l) ∧
            (∀ i N z, z ∈ interpolationStrip 1 → ∀ l,
              ‖fderiv ℝ (fun w => E.background ((U.completeTest i N).value w) l) z 1 +
                Complex.I * fderiv ℝ (fun w => E.background ((U.completeTest i N).value w) l)
                  z Complex.I‖ ≤ 0 * |z.im|) ∧
            (∀ i N J (l : Fin m), ∃ background : ControlledBackground J,
              background.domain = {z : ℂ | (paths i).start < z.re ∧ |z.im| < 1 / 2} ∧
              points i ∈ background.domain ∧
              background.value = (fun z => E.background ((U.completeTest i N).value z) l) ∧
              (∀ u, background.reference u = ((paths i).referenceBackground u l : ℂ)) ∧
              background.constant ≤ bounds J) ∧
            ∀ i N (atom : PacketAtom P.core), atom ∈ atoms →
              ∃ D : Set ℂ,
                ∃ Ev' : LiftedEvaluation atom.function D
                  (samePathInput (paths i) (U.completeTest i N).value),
                  IsOpen D ∧ points i ∈ D ∧
                  D ⊆ (U.completeTest i N).domain ∩ (paths i).domain ∧
                  Ev'.lift = (atom.evaluation (eval (pick i))).lift ∧
                  (∀ w, Ev'.jet w (points i) = (atom.evaluation (eval (pick i))).jet w (points i)) ∧
                  ∀ (r : RepresentativeAt atom.function ((atom.evaluation (eval (pick i))).lift)
                      ((B.test (pick i)).input (points i)))
                    (s : RepresentativeAt atom.function Ev'.lift
                      (samePathInput (paths i) (U.completeTest i N).value (points i))),
                    atom.function.value r.representative =ᶠ[𝓝 ((B.test (pick i)).input (points i))]
                      atom.function.value s.representative := by
  obtain ⟨compactRange, hcompact, hinside, hordinary, tolerance, htol, hrange⟩ :=
    chartInterpolation_compact_region P T
  have controlSource (J : ℕ) := chartPath_controlledBackgrounds_of_compact_strip E hcompact hinside J
  choose bounds hbounds controls using controlSource
  obtain ⟨S, allWindows⟩ := original_admitted_trials_with_common_modulus_on_samples B taylor
    P.core.firstBand P.core.firstBand_zero (P.data.plan T).working.ordinary
    P.data.coherenceOrder enoughTaylor
    (P.data.plan T).working.jetOrder
    (fun S => tolerance / (((sourceTrialRequest taylor (P.data.plan T).working.ordinary
      P.data.coherenceOrder enoughTaylor
      (P.data.plan T).working.jetOrder 1 zero_lt_one).matchOrder + 3 : ℕ) * S.constant))
    (fun S => div_pos htol (mul_pos (by positivity) S.constant_positive))
  refine ⟨compactRange, hcompact, hinside, hordinary, bounds, hbounds, S, ?_⟩
  intro μ
  obtain ⟨modulus, W, hW, lift⟩ := allWindows μ
  refine ⟨modulus, W, hW, ?_⟩
  intro pick points hanchor sampled hready hdomains hatoms hnonreal hangular hsamples
  choose signs bands hangular' using hangular
  obtain ⟨inputs, U, hdata, hadaptive, hamplitude, commonAmplitude, jets, cappedJets, hequiv, complete, constraints, formula⟩ :=
    lift pick points signs bands hnonreal hanchor sampled hready hangular' hsamples
  have certificate : OriginalSelectedCertificate S
      (fun i => (B.test (pick i)).ordinary) inputs U points := {
    anchor := by intro i; rw [hdata]; rfl
    height := by intro i; rw [hdata]; rfl
    sourceJets := by intro i a; rw [hdata]; rfl
    target := by intro i; rw [hdata]; rfl
    adaptive := hadaptive
    amplitude_bound := ⟨trialAmplitudeEnvelope S μ B.angularHeightModulus, commonAmplitude⟩
    equivalent := hequiv
    complete := complete
    constraints := constraints
    formula := formula
  }
  have source (i : ι) := chartInterpolant_entireFreePath P T rfl
    (U.selected i) (B.test (pick i)).path (B.free_rules (pick i))
  choose paths hp using source
  have wholeRange : ∀ i N z, z ∈ interpolationStrip 1 →
      (U.completeTest i N).value z ∈ compactRange := by
    intro i N z hz
    change (U.selected i).test.value z ∈ compactRange
    apply hrange _ rfl S (inputs.datum i) (inputs.bumpScale i)
      (inputs.bump_positive i) (inputs.bump_le i) (U.selected i) _ z hz
      (le_of_lt (show |z.im| < 1 from hz))
    have hpos : 0 < (((sourceTrialRequest taylor (P.data.plan T).working.ordinary
      P.data.coherenceOrder enoughTaylor
      (P.data.plan T).working.jetOrder 1 zero_lt_one).matchOrder + 3 : ℕ) : ℝ) * S.constant :=
        mul_pos (by positivity) S.constant_positive
    have hh := (lt_div_iff₀ hpos).mp (hamplitude i)
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hh
  have hstrip : IsOpen (interpolationStrip 1) :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  let determination : ∀ i, ℕ → Bool → Fin m → BandDetermination (paths i) :=
    fun i N _ _ => Hilbert16.OneRateLayers.PathSupply.chartDetermination E (paths i)
      (U.completeTest i N).value (interpolationStrip 1) hstrip
      (fun z hz => (U.selected i).test.holomorphic z ((U.selected i).domain.symm ▸ hz))
  have hd (i : ι) (N : ℕ) (sign : Bool) (band : Fin m) :
      (determination i N sign band).domain = interpolationStrip 1 := by
    ext z
    change (z ∈ (paths i).domain ∧ z ∈ interpolationStrip 1 ∧
      (U.completeTest i N).value z ∈ E.domain) ↔ z ∈ interpolationStrip 1
    rw [(hp i).1]
    simp only [Set.mem_univ, true_and]
    exact ⟨fun h => h.1, fun h => ⟨h, hinside (wholeRange i N z h)⟩⟩
  refine ⟨inputs, U, paths, determination, certificate, jets, cappedJets, ?_, wholeRange, ?_, ?_, ?_, ?_⟩
  · intro i N sign band
    refine ⟨hd i N sign band, ?_, fun _ => rfl⟩
    rw [hd i N sign band]
    have hh := (inputs.height_small i).trans (lt_min_iff.mp S.radius_small).2
    rw [hdata] at hh
    exact hh
  · intro i
    obtain ⟨hd, hs, ha, hf, he, hm, href, hrules, hbg⟩ := hp i
    exact ⟨hd, hs, ha, hf, he, hm, href, hrules, fun N u hu l => hbg u hu l⟩
  · intro i N z hz l
    exact Hilbert16.OneRateLayers.PathSupply.chartBackground_defect E
      (U.completeTest i N).value l z (hinside (wholeRange i N z hz))
      ((U.selected i).test.holomorphic z ((U.selected i).domain.symm ▸ hz))
  · intro i N J l
    obtain ⟨hd, hs, ha, hf, he, hm, href, hrules, hbg⟩ := hp i
    obtain ⟨background, hdomain, hvalue, hreference, hbound⟩ := controls J
      (U.completeTest i N).value (paths i)
      (fun z hz => (U.selected i).test.holomorphic z ((U.selected i).domain.symm ▸ hz))
      (fun z hz => wholeRange i N z hz)
      (fun u hu l => hbg u (hs ▸ hu) l) l
    refine ⟨background, hdomain, ?_, hvalue, hreference, hbound⟩
    rw [hdomain]
    constructor
    · rw [hs]
      exact (B.test (pick i)).path.anchor_after_start.trans_le
        ((B.test (pick i)).working_anchor_after_tuning.trans (hanchor i))
    · have hh := (inputs.height_small i).trans (lt_min_iff.mp S.radius_small).1
      rw [hdata] at hh
      exact hh
  · intro i N atom hatom
    have hJ : points i ∈ (U.completeTest i N).domain := by
      change points i ∈ (U.selected i).test.domain
      rw [(U.selected i).domain]
      change |(points i).im| < 1
      have hh := (inputs.height_small i).trans (lt_min_iff.mp S.radius_small).2
      rw [hdata] at hh
      change |(points i).im| < 1 at hh
      exact hh
    have hnext : points i ∈ (paths i).domain := by
      rw [(hp i).1]
      exact Set.mem_univ _
    exact freeLogAtom_localContinuation (B.test (pick i)) (eval (pick i)) (paths i) (hp i).2.2.2.1
      atom (U.completeTest i N) (points i) (hatoms i atom hatom) hJ (hdomains i).2
      hnext (hequiv i N).1

/-- A ready input pays the Taylor order for the ordinary interpolation.
Source: 04-calculus.tex:695–711. -/
theorem chartFramePacket_selected_paths_with_certificate {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
    {V : Set (Space k)} (P : ChartFramePacket A word E V)
    (R Q : PacketRequest m n k b) (hQ : complexInterpolationReady P.data R Q)
    (ι : Type) (B : ControlledPacketTests F b (P.data.plan Q).working ι)
    (eval : ∀ i, PacketEvaluation P.core (B.test i))
    (_covers : B.Covers (P.data.plan Q).comparisons)
    (_rooms : ∀ i, ChartTestRooms E (B.test i))
    (taylor : OrdinaryTaylorControl B (P.data.plan Q).working.taylorOrder)
    (atoms : List (PacketAtom P.core)) (T : PacketRequest m n k b)
    (_refines : R.Refines T) (_order : P.data.coherenceOrder ≤ (P.data.plan T).working.jetOrder) :
    type_of% (chartFramePacket_selected_paths_with_certificate_of_taylor_order P Q
      (complexInterpolationReady_taylor P.data R Q hQ) ι B eval taylor atoms T) :=
  chartFramePacket_selected_paths_with_certificate_of_taylor_order P Q
      (complexInterpolationReady_taylor P.data R Q hQ) ι B eval taylor atoms T

#print axioms OriginalSelectedCertificate.strip_derivative_control
#print axioms chartFramePacket_selected_paths_with_certificate_of_taylor_order
#print axioms chartFramePacket_selected_paths_with_certificate

end Hilbert16.InversePackets.DatumEstimates
