import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagCalculus.TrialInterpolationThresholds
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AuxiliaryInterpolationAssembly
import Hilbert16.ChartRoomContinuation.InitialOrdinaryAffineFields
import Hilbert16.ChartRoomContinuation.InitialOrdinarySelection
import Hilbert16.ChartRoomContinuation.InitialOuterThreshold
import Hilbert16.ChartRoomContinuation.InitialSideAuxiliaryTanGap
import Hilbert16.ChartRoomContinuation.InitialSideSelectionThreshold
import Hilbert16.ChartRoomContinuation.InitialSideTargetUnique
import Hilbert16.ChartRoomContinuation.UniformNearHeightInterpolation
import Hilbert16.ImplicitRoots.InterpolationScheme
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FarStart
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
import Hilbert16.Separation.GoodPhase
/-! # Family interpolation with original side targets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation
  Hilbert16.ImplicitRoots Hilbert16.InversePackets.DatumEstimates
open scoped BigOperators Topology

/-- The window estimate when the interpolation can also match an original side.
Source `04-calculus.tex:695–745,775–817`. -/
def InitialSideTrialVerticalApproximation
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (Q : OrdinaryInterpolationRequest n b)
    (T : PacketTest F n b R) (point : ℂ) (trial : ℂ → ComplexSpace n) (L : ℝ) : Prop :=
  ∀ sign j {w : ℂ} {ρ : ℝ}, w.re = point.re → w ∈ (T.geometry.room sign j).domain →
    (4 / 3 : ℝ) * |point.im| ≤ ρ → |w.im| ≤ ρ → ρ ≤ 1 → ρ < Q.width →
    ‖T.ordinary.value w - trial w‖ ≤ L * ρ ^ (Q.errorOrder - 7)

set_option maxHeartbeats 2400000 in
/-- One interpolation scheme, modulus and threshold work throughout the family.
An original side close to the sample's upper edge and a lower good collar
supply mutually exclusive exact auxiliary targets. The selected trial retains
the original value and lower jets at the sample in both cases.
Source `02-flags.tex:581–630` and `04-calculus.tex:695–745,795–817`. -/
theorem initialAuxiliaryTrialSelection_with_side_targets
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {C : RealFlagCoordinates F n b} {R : PacketRequest (m + 1) n k b} {ι : Type}
    (E : FlagChartExtension C) (A : ControlledPacketTests F b R ι) (rooms : FixedChartRooms E A.test)
    (H : OrdinaryTaylorControl A R.taylorOrder) (first : Fin (m + 1)) (room : OrdinaryRoom n b)
    (lower derivatives : ℕ) (order : lower + 10 ≤ R.taylorOrder) (μ : VanishingModulus) (floor : ℝ)
    (half : ∀ i j, (A.test i).geometry.epsilon j ≤ 1 / 2) :
    let Q := sourceAuxiliaryTrialRequest H room lower derivatives (by omega)
    let S := auxiliaryTrialScheme Q
    ∃ (ω : VanishingModulus) (threshold : RateThreshold (m + 1)) (L : ℝ), 0 ≤ L ∧
      (∀ e ∈ threshold.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ points : ι → ℂ,
        (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
        (∀ i j a, 0 < a → a ≤ R.taylorOrder →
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
          (∀ i sign j, NearOriginalSide (A.test i) (points i) sign j →
            let w := atHeight sign (points i).re (((A.test i).geometry.room sign j).side (points i).re)
            (selected i).test.value w = (A.test i).ordinary.value w) ∧
          (∀ i, PreservesOrdinaryAffineEquations b (A.test i).ordinary.value (selected i).test.value) ∧
          ∀ i, InitialSideTrialVerticalApproximation Q (A.test i) (points i) (selected i).test.value L := by
  classical
  let Q := sourceAuxiliaryTrialRequest H room lower derivatives (by omega)
  let S := auxiliaryTrialScheme Q
  have matchOrder : Q.matchOrder = R.taylorOrder := rfl
  have errorOrder : Q.errorOrder = R.taylorOrder + 1 := rfl
  have lowerOrder : Q.lowerOrder = lower := rfl
  obtain ⟨goodSmall, goodThreshold, goodBound, goodNonnegative, goodGate, selectGood⟩ :=
    initialAuxiliaryTrialSelection_canonical_on_vertical_window E A rooms H first room
      lower derivatives (by omega) μ floor
  let η := (iScale Q) ^ 2 / (256 * A.commonBound * (1 + A.commonBound) ^ 6)
  have scalePositive := iScale_pos Q
  have commonPositive := A.commonBound_positive
  have gapPositive : 0 < η := by dsimp only [η]; positivity
  obtain ⟨δ, factor, sideBound, δPositive, factorPositive, sideNonnegative, selectSide⟩ :=
    uniformNearHeightInterpolation_on_vertical_window_exists Q (K := H.constant) (q := 3 / 8)
      H.constant_positive.le (by change H.constant < H.constant + 1; linarith)
      gapPositive (by norm_num) (by omega) (by omega)
  let L := max goodBound sideBound
  have Lnonnegative : 0 ≤ L := goodNonnegative.trans (le_max_left _ _)
  let heights := A.angularHeightModulus
  let primarySmall := trialAmplitudeEnvelope S μ heights
  let sideSmall : VanishingModulus :=
    { value := fun u => factor * (primarySmall.value u + heights.value u)
      nonnegative := fun u =>
        mul_nonneg factorPositive.le (add_nonneg (primarySmall.nonnegative u) (heights.nonnegative u))
      tends_zero := by
        simpa only [add_zero, mul_zero] using
          ((primarySmall.tends_zero.add heights.tends_zero).const_mul factor) }
  let ω : VanishingModulus :=
    { value := fun u => goodSmall.value u + sideSmall.value u
      nonnegative := fun u => add_nonneg (goodSmall.nonnegative u) (sideSmall.nonnegative u)
      tends_zero := by simpa only [add_zero] using goodSmall.tends_zero.add sideSmall.tends_zero }
  let radius := min δ (iRadius Q)
  have radiusPositive := lt_min δPositive (iRadius_pos Q)
  have heightsEventually := heights.tends_zero.eventually (gt_mem_nhds radiusPositive)
  have primaryEventually := primarySmall.tends_zero.eventually (gt_mem_nhds δPositive)
  have sideEventually := sideSmall.tends_zero.eventually (gt_mem_nhds (iRadius_pos Q))
  obtain ⟨start, startReady⟩ :=
    eventually_atTop.mp (heightsEventually.and (primaryEventually.and sideEventually))
  obtain ⟨farThreshold, farGate, farReady⟩ := far_start_threshold A first start
  obtain ⟨rateThreshold, rateGate, rateReady⟩ := initialSideSelectionThreshold_exists A
  obtain ⟨errorThreshold, errorGate, errorReady⟩ := initialOuterThreshold_exists A first 0
  let threshold : RateThreshold (m + 1) :=
    ⟨goodThreshold.comparisons ++ (farThreshold.comparisons ++
      (rateThreshold.comparisons ++ errorThreshold.comparisons))⟩
  refine ⟨ω, threshold, L, Lnonnegative, ?_, ?_⟩
  · intro e he
    simp only [threshold, List.mem_append] at he
    rcases he with h | h | h | h
    · exact goodGate e h
    · exact farGate e h
    · exact rateGate e h
    · exact errorGate e h
  intro points anchors jets ready nonreal inRooms realRoom
  have goodReady (i : ι) : goodThreshold.Ready (A.test i).path (points i).re :=
    fun e he => ready i e (List.mem_append_left _ he)
  obtain ⟨Igood, Jgood, smallGood, late, dataGood, exactGood, affineGood, windowGood⟩ :=
    selectGood points anchors jets goodReady nonreal inRooms realRoom
  have member (i : ι) :
      ∃ (D : OrdinaryInterpolationDatum Q) (c₀ : ℝ)
        (J : LowerJetInterpolant Q D S.scale c₀ S.constant),
        0 < c₀ ∧ c₀ ≤ S.scale ∧ |D.height| < S.radius ∧
        interpolationAmplitude D c₀ < S.radius ∧ interpolationAmplitude D c₀ ≤ ω.value D.anchor ∧
        (D.anchor = (points i).re ∧ D.height = (points i).im ∧ D.target = (A.test i).ordinary.value (points i) ∧
          ∀ a, a ≤ lower → D.jet a = (A.test i).ordinary.sourceJet a (points i).re) ∧
        (∀ sign j, InLowerGoodHalf (A.test i) (points i) sign j →
          let w := atHeight sign (points i).re (((A.test i).geometry.room sign j).good (points i).re)
          J.test.value w = (A.test i).ordinary.value w) ∧
        (∀ sign j, NearOriginalSide (A.test i) (points i) sign j →
          let w := atHeight sign (points i).re (((A.test i).geometry.room sign j).side (points i).re)
          J.test.value w = (A.test i).ordinary.value w) ∧
        PreservesOrdinaryAffineEquations b (A.test i).ordinary.value J.test.value ∧
        InitialSideTrialVerticalApproximation Q (A.test i) (points i) J.test.value L := by
    let T := A.test i
    let z := points i
    by_cases active : ∃ sign j, NearOriginalSide T z sign j
    · obtain ⟨sign, j, near⟩ := active
      have farHere : farThreshold.Ready T.path z.re := fun e he =>
        ready i e (List.mem_append_right _ (List.mem_append_left _ he))
      have rateHere : rateThreshold.Ready T.path z.re := fun e he =>
        ready i e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))
      have errorHere : errorThreshold.Ready T.path z.re := fun e he =>
        ready i e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he)))
      obtain ⟨heightsSmall, primaryShort, sideShort⟩ :=
        startReady z.re (farReady i z.re (anchors i) farHere)
      obtain ⟨rates, gaps⟩ := rateReady i z.re rateHere
      have error := (errorReady i z.re (anchors i) errorHere).1
      have startCommon := T.commonStart_lt_workingAnchor.trans_le (anchors i)
      obtain ⟨unique, noGood⟩ :=
        initialBand_side_target_unique E T (rooms.1 i) startCommon error rates (half i) gaps near
      have actualHeight : |z.im| ≤ heights.value z.re :=
        A.angular_height_bound i sign j near.1
      have heightShort : |z.im| < radius := actualHeight.trans_lt heightsSmall
      have pole : iScale Q * |z.im| < Real.pi / 2 := by
        have heightWidth := ((heightShort.trans_le (min_le_right _ _)).le).trans (iRadius_le_width Q)
        have scaled := mul_le_mul_of_nonneg_left heightWidth scalePositive.le
        linarith only [scaled, iScale_mul_width Q, Real.pi_pos]
      let w := atHeight sign z.re ((T.geometry.room sign j).side z.re)
      have wRe : w.re = z.re := atHeight_re _ _ _
      obtain ⟨sideInside, comparable, smaller, separated⟩ :=
        initialBand_auxiliary_side_tan_gap E A rooms.1 scalePositive i near.1 near.2.1
          error (rates j) (half i j) pole near.2.2.2
      have taylorError (s : Bool) (l : Fin (m + 1)) (y : ℂ) (same : y.re = z.re)
          (inside : y ∈ (T.geometry.room s l).domain) (a : Fin n) :
          ‖T.ordinary.value y a - realTaylor Q.matchOrder
            (fun v => (T.ordinary.real_reference v a : ℂ)) z.re y.im‖ ≤
            H.constant * |y.im| ^ Q.errorOrder := by
        have point : (y.re : ℂ) + Complex.I * y.im = y := by apply Complex.ext <;> simp
        have bound := H.comparison i s l a y.re y.im (by rwa [point]) (T.cut_le_re_of_mem_room inside)
        rw [point, same] at bound
        simpa only [matchOrder, errorOrder] using bound
      let original := originalTrialDatum Q T.ordinary z (nonreal i) (realRoom i)
        (fun a => (taylorError sign j z rfl near.1 a).trans (mul_le_mul_of_nonneg_right
          (by change H.constant ≤ H.constant + 1; linarith) (pow_nonneg (abs_nonneg _) _)))
      let bump := trialBumpScale S original
      have bumpPositive := trialBumpScale_positive S original
      have bumpLe := trialBumpScale_le S original
      have amplitudePrimary : interpolationAmplitude original bump ≤ primarySmall.value z.re := by
        apply interpolationAmplitude_le_envelope S original μ heights _ actualHeight
        intro a positive atMost
        refine (pi_norm_le_iff_of_nonneg (μ.nonnegative _)).2 fun l => ?_
        have h := jets i l a positive (matchOrder ▸ atMost)
        rw [← T.ordinary.sourceJet_complex, Complex.norm_real] at h
        exact h
      have boundAt (s : Bool) (l : Fin (m + 1)) (y : ℂ) (same : y.re = z.re)
          (inside : y ∈ (T.geometry.room s l).domain) (a : Fin n) :
          ‖T.ordinary.value y a - ∑ r ∈ Finset.range (Q.matchOrder + 1),
              (Complex.I * (y.im : ℂ)) ^ r / (r.factorial : ℂ) * (original.jet r a : ℂ)‖ ≤
            H.constant * |y.im| ^ Q.errorOrder := by
        simpa only [realTaylor, original, originalTrialDatum, OrdinaryTest.sourceJet_complex] using
          taylorError s l y same inside a
      have primaryTarget : ‖original.target - (fun a => ∑ r ∈ Finset.range (Q.matchOrder + 1),
            (Complex.I * (original.height : ℂ)) ^ r / (r.factorial : ℂ) * (original.jet r a : ℂ))‖ ≤
          H.constant * |original.height| ^ Q.errorOrder := by
        apply (pi_norm_le_iff_of_nonneg (mul_nonneg H.constant_positive.le (pow_nonneg (abs_nonneg _) _))).2
        intro a
        exact boundAt sign j z rfl near.1 a
      have sideTarget (a : Fin n) :
          ‖T.ordinary.value w a - ∑ r ∈ Finset.range (Q.matchOrder + 1),
              (Complex.I * (w.im : ℂ)) ^ r / (r.factorial : ℂ) * (original.jet r a : ℂ)‖ ≤
            H.constant * |original.height| ^ Q.errorOrder :=
        (boundAt sign j w wRe sideInside a).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg w.im) smaller.le _) H.constant_positive.le)
      obtain ⟨D, J, anchor, height, target, kept, value, amplitude, rows, compareWindow⟩ :=
        selectSide original bump w.im bumpPositive bumpLe (amplitudePrimary.trans_lt primaryShort)
          comparable smaller.le (heightShort.trans_le (min_le_left _ _)) separated primaryTarget
          (T.ordinary.value w) sideTarget
      have amplitudeSide : interpolationAmplitude D bump ≤ sideSmall.value z.re :=
        amplitude.trans (mul_le_mul_of_nonneg_left (add_le_add amplitudePrimary actualHeight) factorPositive.le)
      have inRealDomain : (z.re : ℂ) ∈ T.ordinary.domain :=
        (T.room_ordinary_range (T.root_ray_of_anchor_le (0 : Fin (m + 1)) rfl true (anchors i))).1
      refine ⟨D, bump, J, bumpPositive, bumpLe, ?_, amplitudeSide.trans_lt sideShort, ?_,
        ⟨anchor, height, target, fun a ha => kept a ha⟩, ?_, ?_,
        originalAuxiliaryInterpolation_preservesAffine Q T.ordinary z w
          (nonreal i) (realRoom i) _ inRealDomain rows, ?_⟩
      · rw [height]
        exact heightShort.trans_le (min_le_right _ _)
      · rw [anchor]
        exact amplitudeSide.trans (le_add_of_nonneg_left (goodSmall.nonnegative _))
      · intro s l good
        exact (noGood s l good).elim
      · intro s l other
        have equality := unique s l other
        have hsign := congrArg Prod.fst equality
        have hband := congrArg Prod.snd equality
        dsimp only at hsign hband
        subst s
        subst l
        have point : (z.re : ℂ) + Complex.I * w.im = w := by apply Complex.ext <;> simp [wRe]
        change J.test.value ((z.re : ℂ) + Complex.I * w.im) = T.ordinary.value w at value
        rw [point] at value
        exact value
      · intro s l y ρ same inside primary radius heightUnit width
        have heightWindow : |original.height| ≤ ρ := by
          change |z.im| ≤ ρ
          change (4 / 3 : ℝ) * |z.im| ≤ ρ at primary
          linarith only [primary, abs_nonneg z.im]
        have ρNonnegative := (abs_nonneg y.im).trans radius
        have powerBound : |y.im| ^ Q.errorOrder ≤ ρ ^ (Q.errorOrder - 1) :=
          (pow_le_pow_left₀ (abs_nonneg y.im) radius _).trans
            (pow_le_pow_of_le_one ρNonnegative heightUnit (Nat.sub_le _ _))
        have errorWindow (a : Fin n) := (boundAt s l y same inside a).trans
          (mul_le_mul_of_nonneg_left powerBound H.constant_positive.le)
        have point : (original.anchor : ℂ) + Complex.I * y.im = y := by
          apply Complex.ext <;> simp [original, originalTrialDatum, same, z]
        have bound := compareWindow y.im ρ heightWindow radius heightUnit width (T.ordinary.value y) errorWindow
        rw [point] at bound
        exact bound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ρNonnegative _))
    · refine ⟨Igood.datum i, Igood.bumpScale i, Jgood i, Igood.bump_positive i, Igood.bump_le i,
        Igood.height_small i, Igood.amplitude_small i, ?_, dataGood i, exactGood i,
        fun s l h => (active ⟨s, l, h⟩).elim, affineGood i, ?_⟩
      · have amplitude := Igood.amplitude_bound i
        rw [smallGood] at amplitude
        exact amplitude.trans (le_add_of_nonneg_right (sideSmall.nonnegative _))
      · intro s l y ρ same inside primary radius unit width
        have ρNonnegative := (abs_nonneg y.im).trans radius
        have bound : ‖T.ordinary.value y - (Jgood i).test.value y‖ ≤ goodBound * ρ ^ (Q.errorOrder - 3) :=
          windowGood i s l same inside primary radius unit width
        have exponent : Q.errorOrder - 7 ≤ Q.errorOrder - 3 := by omega
        exact bound.trans
          (mul_le_mul (le_max_left _ _) (pow_le_pow_of_le_one ρNonnegative unit exponent)
            (pow_nonneg ρNonnegative _) Lnonnegative)
  choose data bump selected bumpPositive bumpLe heightSmall amplitudeSmall amplitudeBound
    identities exactGood' exactSide rows' window using member
  let I : OrdinaryInterpolationFamilyInput S ι :=
    { datum := data
      bumpScale := bump
      bump_positive := bumpPositive
      bump_le := bumpLe
      height_small := heightSmall
      amplitude_small := amplitudeSmall
      small := ω
      amplitude_bound := amplitudeBound }
  exact ⟨I, selected, rfl, late, identities, exactGood', exactSide, rows', window⟩

#print axioms initialAuxiliaryTrialSelection_with_side_targets

end Hilbert16.FramePolynomial.ChartRoomAssembly
