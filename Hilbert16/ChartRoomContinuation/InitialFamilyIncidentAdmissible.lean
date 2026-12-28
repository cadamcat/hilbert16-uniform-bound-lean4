import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.InterpolationTests
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialAdmissibleChartGeometry
import Hilbert16.ChartRoomContinuation.InitialBandComparisonThreshold
import Hilbert16.ChartRoomContinuation.InitialMatchedIncidentAdmissiblePower
import Hilbert16.ChartRoomContinuation.InitialOrdinaryAffineFields
import Hilbert16.ChartRoomContinuation.InitialOrdinarySelection
import Hilbert16.ChartRoomContinuation.InitialPastHalfOriginalSide
import Hilbert16.ChartRoomContinuation.InitialPolynomialChartTrials
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputRooms
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # The common family choices for retaining incident chart bands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.PackageProofs.RetainedContours Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

/-- Choose one ordinary scheme, one compact chart range, and all numerical
column bounds before the samples. The geometry at the selected samples
then retains every incident original band.
Source `02-flags.tex:581–630,659–697`, `03-separation.tex:91–112`, and
`04-calculus.tex:46–57,695–745,751–817`. -/
theorem initialChartTrial_incident_admissible_power
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R₀ : PacketRequest (m + 1) n k b} {ι : Type}
    (A : ControlledPacketTests F b R₀ ι) (rooms : FixedChartRooms E A.test)
    (H : OrdinaryTaylorControl A R₀.taylorOrder) (R : PacketRequest (m + 1) n k b)
    (lower derivatives : ℕ) (order : lower + 10 ≤ R₀.taylorOrder) (μ : VanishingModulus) (floor : ℝ)
    (half : ∀ i j, (A.test i).geometry.epsilon j ≤ 1 / 2) {cap : ℝ} (capLarge : 32 ≤ cap) :
    let D := initialChartRetainedData C (Nat.succ_pos m) E
    let room := (D.plan R).working.ordinary
    let Q := sourceAuxiliaryTrialRequest H room lower derivatives (by omega)
    ∃ (S : OrdinaryInterpolationScheme Q) (ω : VanishingModulus) (threshold : RateThreshold (m + 1))
      (compactRange : Set (ComplexSpace n)),
      IsCompact compactRange ∧ compactRange ⊆ E.domain ∧ compactRange ⊆ room.larger ∧
      (∀ e ∈ threshold.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ points : ι → ℂ,
        (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
        (∀ i j a, 0 < a → a ≤ R₀.taylorOrder →
          ‖realJet a (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re‖ ≤ μ.value (points i).re) →
        (∀ i, threshold.Ready (A.test i).path (points i).re) →
        (∀ i, (points i).im ≠ 0) →
        (∀ i, ∃ sign j, points i ∈ ((A.test i).geometry.room sign j).domain) →
        (∀ i, (fun j => ((A.test i).ordinary.real_reference (points i).re j : ℂ)) ∈ room.smaller) →
        ∃ (I : OrdinaryInterpolationFamilyInput S ι) (selected : ∀ i,
            LowerJetInterpolant Q (I.datum i) S.scale (I.bumpScale i) S.constant),
          I.small = ω ∧ (∀ i, floor ≤ (points i).re) ∧
          (∀ i, (I.datum i).anchor = (points i).re ∧ (I.datum i).height = (points i).im ∧
            (I.datum i).target = (A.test i).ordinary.value (points i) ∧
            ∀ a, a ≤ lower → (I.datum i).jet a = (A.test i).ordinary.sourceJet a (points i).re) ∧
          (∀ i sign j, InLowerGoodHalf (A.test i) (points i) sign j →
            let w := atHeight sign (points i).re (((A.test i).geometry.room sign j).good (points i).re)
            (selected i).test.value w = (A.test i).ordinary.value w) ∧
          (∀ i sign j, PastHalfOriginalSide (A.test i) (points i) sign j →
            let w := atHeight sign (points i).re (((A.test i).geometry.room sign j).side (points i).re)
            (selected i).test.value w = (A.test i).ordinary.value w) ∧
          (∀ i, PreservesOrdinaryAffineEquations b (A.test i).ordinary.value (selected i).test.value) ∧
          (∀ i, MapsTo (selected i).test.value (interpolationStrip 1) compactRange) ∧
          ∀ i (G : InitialAdmissibleChartGeometry E (A.test i) (points i) (selected i).test cap) sign j,
            points i ∈ ((A.test i).geometry.room sign j).domain → points i ∈ (G.geometry.room sign j).domain := by
  let D := initialChartRetainedData C (Nat.succ_pos m) E
  let room := (D.plan R).working.ordinary
  let Q := sourceAuxiliaryTrialRequest H room lower derivatives (by omega)
  let q := Q.errorOrder - 7
  have errorOrder : Q.errorOrder = R₀.taylorOrder + 1 := rfl
  have qLarge : 3 ≤ q := by dsimp only [q]; omega
  obtain ⟨S, ω, selectThreshold, compactRange, η, L, compact, chart, larger, ηPositive, Lnonnegative,
      selectGate, select⟩ :=
    initialChartTrial_backgrounds_with_polynomial_side_targets E A rooms H R lower derivatives order μ floor half
  have capPositive : 0 < cap := lt_of_lt_of_le (by norm_num) capLarge
  obtain ⟨w, K, θ, bandThreshold, _, sideEq, Knonnegative, θPositive, angle, bandGate, bounds⟩ :=
    initialBandComparisonThreshold_exists E A rooms 0 q L ηPositive capPositive
  let threshold : RateThreshold (m + 1) := ⟨selectThreshold.comparisons ++ bandThreshold.comparisons⟩
  refine ⟨S, ω, threshold, compactRange, compact, chart, larger, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with selected | band
    · exact selectGate e selected
    · exact bandGate e band
  intro points anchors jets ready nonreal inRooms realRoom
  have selectReady (i : ι) : selectThreshold.Ready (A.test i).path (points i).re :=
    fun e he => ready i e (List.mem_append_left _ he)
  obtain ⟨I, selected, small, late, datum, good, side, rows, strip, background⟩ :=
    select points anchors jets selectReady nonreal inRooms realRoom
  refine ⟨I, selected, small, late, datum, good, side, rows, strip, ?_⟩
  intro i G sign j inside
  let T := A.test i
  let z := points i
  have bandReady : bandThreshold.Ready T.path z.re :=
    fun e he => ready i e (List.mem_append_right _ he)
  obtain ⟨error, rates, weighted, column⟩ := bounds i z.re (anchors i) bandReady
  have oldLate : T.geometry.commonStart < z.re := T.commonStart_lt_workingAnchor.trans_le (anchors i)
  have location : interpolationPoint (I.datum i) = z := by
    rw [interpolationPoint, (datum i).1, (datum i).2.1]
    apply Complex.ext <;> simp [z]
  have value : (selected i).test.value z = T.ordinary.value z :=
    ((congrArg (selected i).test.value location).symm.trans (selected i).target).trans (datum i).2.2.1
  have refLarge (l : Fin (m + 1)) := (column l).1
  have exponential (l : Fin (m + 1)) :
      G.geometry.constant * (1 + G.path.referenceLog l z.re) ^ G.geometry.bufferPower ≤
        Real.exp (G.path.referenceLog l z.re) := by
    have one : 1 ≤ 1 + G.path.referenceLog l z.re := by
      rw [← (G.matched l).1]
      linarith only [refLarge l]
    have product := mul_le_mul G.capBound (pow_le_pow_right₀ one G.buffer_six)
      (pow_nonneg (zero_le_one.trans one) _) capPositive.le
    refine product.trans ?_
    rw [← (G.matched l).1]
    exact (column l).2.2.1
  have upper (s : Bool) (l : Fin (m + 1)) :
      (G.geometry.room s l).upper z.re = (G.geometry.room s l).side z.re +
        2 * (2 / (G.geometry.constant * G.path.rate l z.re *
          (1 + G.path.referenceLog l z.re) ^ G.geometry.bufferPower)) := by
    have hz : (G.geometry.room s l).start < z.re :=
      (G.geometry.common_start s l).trans_lt G.geometryLate
    obtain ⟨width, h⟩ := G.upperShape s l z.re hz
    rw [h, width]
  have ratio (l a : Fin (m + 1)) (h : l < a) :
      Real.exp (T.path.referenceLog a z.re) ≤
        (1 / (16 * T.geometry.sideWeight * ((m + 1 : ℕ) : ℝ))) * Real.exp (T.path.referenceLog l z.re) := by
    rw [sideEq i]
    exact (column l).2.2.2.2.1 a h
  have aligned (s : Bool) (l : Fin (m + 1)) (near : PastHalfOriginalSide T z s l) :
      (T.geometry.room s l).side z.re ≤ (G.geometry.room s l).side z.re :=
    G.aligned s l near (side i s l near)
  exact initialMatchedChart_incident_admissible_power E T (rooms.1 i) (selected i).test G.geometry G.setup
    G.determination G.weight G.power z G.setupLate oldLate G.geometryLate G.angle value G.freeLog G.matched
    error G.error rates Knonnegative Lnonnegative (A.geometry_bound i) θPositive (angle i)
    qLarge (fun l => (column l).2.2.2.2.2) weighted (background i) (good i) G.collar G.root
    G.compatible refLarge G.buffer_old G.buffer_six exponential ratio
    G.side upper aligned sign j inside

#print axioms initialChartTrial_incident_admissible_power

end Hilbert16.FramePolynomial.ChartRoomAssembly
