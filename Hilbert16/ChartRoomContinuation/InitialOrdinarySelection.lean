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
import Hilbert16.ChartRoomContinuation.AuxiliaryInterpolationResidual
import Hilbert16.ChartRoomContinuation.InitialAuxiliaryTargets
import Hilbert16.ChartRoomContinuation.InitialLowerHalfCollar
import Hilbert16.ChartRoomContinuation.InitialOrdinaryAffineFields
import Hilbert16.ChartRoomContinuation.UniformAuxiliaryInterpolation
import Hilbert16.ImplicitRoots.InterpolationCoefficients
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationScheme
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Original
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FarStart
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.Separation.GoodPhase
/-! # Simultaneous ordinary interpolation at the old complex samples -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation
  Hilbert16.ImplicitRoots Hilbert16.InversePackets.DatumEstimates
open scoped BigOperators Topology

/-- Leave a fixed allowance for changing the initial higher jets.
Source: `04-calculus.tex:695–712,741–745`. -/
def sourceAuxiliaryTrialRequest {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    (H : OrdinaryTaylorControl A R.taylorOrder) (room : OrdinaryRoom n b)
    (lower derivatives : ℕ) (order : lower + 6 ≤ R.taylorOrder) : OrdinaryInterpolationRequest n b :=
  { sourceTrialRequest H room lower (by omega) derivatives 1 one_pos with
    targetError := H.constant + 1
    targetError_nonnegative := by linarith [H.constant_positive] }

/-- The fixed-scale interpolation scheme used for choosing auxiliary chart targets. -/
def auxiliaryTrialScheme {n : ℕ} {b : Space n} (Q : OrdinaryInterpolationRequest n b) :
    OrdinaryInterpolationScheme Q where
  scale := iScale Q
  scale_positive := iScale_pos Q
  pole_margin := by linarith [iScale_mul_width Q, Real.pi_pos]
  radius := iRadius Q
  radius_positive := iRadius_pos Q
  radius_small := lt_min (by linarith [iRadius_le_width Q, Q.width_positive])
    (by linarith [iRadius_le_half Q])
  constant := iConst Q
  constant_positive := iConst_pos Q
  interpolate := fun D _ positive scale height amplitude => iInterpolant Q D positive scale height amplitude

/-- The sample is in the lower half of the band's original good collar.
Source: `02-flags.tex:581–619`. -/
def InLowerGoodHalf {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (z : ℂ) (sign : Bool) (j : Fin m) : Prop :=
  let room := T.geometry.room sign j
  room.good z.re - room.collarWidth z.re ≤ signedHeight sign z ∧
    signedHeight sign z ≤ room.good z.re - room.collarWidth z.re / 2

/-- At the real column of the selected sample, the ordinary interpolant
approximates the original test throughout a small vertical window in the
original rooms. The window contains the primary and any auxiliary height.
Source: `04-calculus.tex:695–745,775–812`. -/
def InitialTrialVerticalApproximation
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (Q : OrdinaryInterpolationRequest n b)
    (T : PacketTest F n b R) (point : ℂ) (trial : ℂ → ComplexSpace n) (L : ℝ) : Prop :=
  ∀ sign j {w : ℂ} {ρ : ℝ}, w.re = point.re → w ∈ (T.geometry.room sign j).domain →
    (4 / 3 : ℝ) * |point.im| ≤ ρ → |w.im| ≤ ρ → ρ ≤ 1 → ρ < Q.width →
    ‖T.ordinary.value w - trial w‖ ≤ L * ρ ^ (Q.errorOrder - 3)

set_option maxHeartbeats 1600000 in
/-- With one set of constants chosen before the samples, the two-target
selection also controls the ordinary values on the vertical windows used
to compare the original contours.
Source: `04-calculus.tex:46–57,695–745,751–817`. -/
theorem initialAuxiliaryTrialSelection_canonical_on_vertical_window
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {C : RealFlagCoordinates F n b} {R : PacketRequest (m + 1) n k b} {ι : Type}
    (E : FlagChartExtension C) (A : ControlledPacketTests F b R ι) (rooms : FixedChartRooms E A.test)
    (H : OrdinaryTaylorControl A R.taylorOrder) (first : Fin (m + 1)) (room : OrdinaryRoom n b)
    (lower derivatives : ℕ) (order : lower + 6 ≤ R.taylorOrder) (μ : VanishingModulus) (floor : ℝ) :
    let Q := sourceAuxiliaryTrialRequest H room lower derivatives order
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
          (∀ i, PreservesOrdinaryAffineEquations b (A.test i).ordinary.value (selected i).test.value) ∧
          ∀ i, InitialTrialVerticalApproximation Q (A.test i) (points i) (selected i).test.value L := by
  classical
  let Q := sourceAuxiliaryTrialRequest H room lower derivatives order
  let S := auxiliaryTrialScheme Q
  have scalePositive : 0 < iScale Q := iScale_pos Q
  have hmatch : Q.matchOrder = R.taylorOrder := rfl
  have herr : Q.errorOrder = R.taylorOrder + 1 := rfl
  have hlower : Q.lowerOrder = lower := rfl
  obtain ⟨η, ηPositive, targets⟩ := initialBand_auxiliary_targets E A rooms H scalePositive
  obtain ⟨δ, factor, twoBound, δPositive, factorPositive, twoNonnegative, interpolateTwo⟩ :=
    uniformAuxiliaryInterpolation_on_vertical_window_exists Q (K := H.constant) H.constant_positive.le
      (by change H.constant < H.constant + 1; linarith) ηPositive (by omega) (by omega)
  let initialBound := bumpConst (Q.matchOrder + 1) + basisConst Q.width (Q.matchOrder + 1) * coeffSum Q
  let primaryBound := H.constant + initialBound + iConst Q * (1 + Q.targetError) * 2 ^ (Q.lowerOrder + 3)
  let L := max twoBound primaryBound
  have Lnonnegative : 0 ≤ L := twoNonnegative.trans (le_max_left _ _)
  let hμ := A.angularHeightModulus
  let oldμ := trialAmplitudeEnvelope S μ hμ
  let ω : VanishingModulus :=
    { value := fun u => (1 + factor) * (oldμ.value u + hμ.value u)
      nonnegative := fun u => mul_nonneg (by positivity) (add_nonneg (oldμ.nonnegative u) (hμ.nonnegative u))
      tends_zero := by simpa only [add_zero, mul_zero] using
        ((oldμ.tends_zero.add hμ.tends_zero).const_mul (1 + factor)) }
  have radiusPositive := iRadius_pos Q
  let ρ := min δ (iRadius Q)
  have ρPositive : 0 < ρ := lt_min δPositive radiusPositive
  have heightsEventually := hμ.tends_zero.eventually (gt_mem_nhds ρPositive)
  have amplitudesEventually := oldμ.tends_zero.eventually (gt_mem_nhds ρPositive)
  have newEventually := ω.tends_zero.eventually (gt_mem_nhds radiusPositive)
  obtain ⟨start, startReady⟩ := eventually_atTop.mp (heightsEventually.and (amplitudesEventually.and newEventually))
  obtain ⟨threshold, shapes, far⟩ := far_start_threshold A first (max start floor)
  refine ⟨ω, threshold, L, Lnonnegative, shapes, ?_⟩
  intro points anchors jets ready nonreal inRooms realRoom
  have late (i : ι) := far i (points i).re (anchors i) (ready i)
  have thresholds (i : ι) : hμ.value (points i).re < ρ ∧ oldμ.value (points i).re < ρ ∧
      ω.value (points i).re < iRadius Q := startReady _ ((le_max_left _ _).trans (late i))
  choose signs bands admitted using inRooms
  have oldError (i : ι) (j : Fin n) :
      ‖(A.test i).ordinary.value (points i) j - realTaylor Q.matchOrder
        (fun t => ((A.test i).ordinary.real_reference t j : ℂ)) (points i).re (points i).im‖ ≤
        H.constant * |(points i).im| ^ Q.errorOrder := by
    have point : ((points i).re : ℂ) + Complex.I * (points i).im = points i := by apply Complex.ext <;> simp
    rw [hmatch, herr]
    simpa only [point] using H.comparison i (signs i) (bands i) j (points i).re (points i).im
      (by rw [point]; exact admitted i) ((A.test i).cut_le_re_of_mem_room (admitted i))
  let original (i : ι) := originalTrialDatum Q (A.test i).ordinary (points i) (nonreal i) (realRoom i)
    (fun j => (oldError i j).trans (mul_le_mul_of_nonneg_right
      (by change H.constant ≤ H.constant + 1; linarith) (pow_nonneg (abs_nonneg _) _)))
  let bump (i : ι) := trialBumpScale S (original i)
  have bumpPositive (i : ι) : 0 < bump i := trialBumpScale_positive S (original i)
  have bumpLe (i : ι) : bump i ≤ S.scale := trialBumpScale_le S (original i)
  have oldHeight (i : ι) : |(original i).height| ≤ hμ.value (points i).re :=
    A.angular_height_bound i (signs i) (bands i) (admitted i)
  have oldAmplitude (i : ι) : interpolationAmplitude (original i) (bump i) ≤ oldμ.value (points i).re := by
    apply interpolationAmplitude_le_envelope S (original i) μ hμ _ (oldHeight i)
    intro a positive atMost
    refine (pi_norm_le_iff_of_nonneg (μ.nonnegative _)).2 fun j => ?_
    have h := jets i j a positive (hmatch ▸ atMost)
    rw [← (A.test i).ordinary.sourceJet_complex, Complex.norm_real] at h
    exact h
  have windowError (i : ι) (s : Bool) (j : Fin (m + 1)) (y : ℂ)
      (column : y.re = (points i).re) (inside : y ∈ ((A.test i).geometry.room s j).domain)
      (r : ℝ) (height : |y.im| ≤ r) (unit : r ≤ 1) (l : Fin n) :
      ‖(A.test i).ordinary.value y l - ∑ a ∈ Finset.range (Q.matchOrder + 1),
          (Complex.I * (y.im : ℂ)) ^ a / (a.factorial : ℂ) * ((original i).jet a l : ℂ)‖ ≤
        H.constant * r ^ (Q.errorOrder - 1) := by
    have point : (y.re : ℂ) + Complex.I * y.im = y := by apply Complex.ext <;> simp
    have old := H.comparison i s j l y.re y.im (by rwa [point]) ((A.test i).cut_le_re_of_mem_room inside)
    rw [point, column] at old
    have taylor : ‖(A.test i).ordinary.value y l - ∑ a ∈ Finset.range (Q.matchOrder + 1),
          (Complex.I * (y.im : ℂ)) ^ a / (a.factorial : ℂ) * ((original i).jet a l : ℂ)‖ ≤
        H.constant * |y.im| ^ Q.errorOrder := by
      simpa only [realTaylor, original, originalTrialDatum, OrdinaryTest.sourceJet_complex, hmatch, herr] using old
    exact taylor.trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (abs_nonneg _) height _).trans
        (pow_le_pow_of_le_one ((abs_nonneg _).trans height) unit (Nat.sub_le _ _))) H.constant_positive.le)
  have member (i : ι) : ∃ (D : OrdinaryInterpolationDatum Q)
      (J : LowerJetInterpolant Q D S.scale (bump i) S.constant),
      D.anchor = (points i).re ∧ D.height = (points i).im ∧ D.target = (A.test i).ordinary.value (points i) ∧
      (∀ a, a ≤ lower → D.jet a = (A.test i).ordinary.sourceJet a (points i).re) ∧
      interpolationAmplitude D (bump i) ≤ ω.value (points i).re ∧
      (∀ sign j, InLowerGoodHalf (A.test i) (points i) sign j →
        let w := atHeight sign (points i).re (((A.test i).geometry.room sign j).good (points i).re)
        J.test.value w = (A.test i).ordinary.value w) ∧
      PreservesOrdinaryAffineEquations b (A.test i).ordinary.value J.test.value ∧
      InitialTrialVerticalApproximation Q (A.test i) (points i) J.test.value L := by
    let z := points i
    have inRealDomain : (z.re : ℂ) ∈ (A.test i).ordinary.domain :=
      ((A.test i).room_ordinary_range
        ((A.test i).root_ray_of_anchor_le (0 : Fin (m + 1)) rfl true (anchors i))).1
    have hδ : interpolationAmplitude (original i) (bump i) < δ :=
      (oldAmplitude i).trans_lt ((thresholds i).2.1.trans_le (min_le_left _ _))
    have hRadius : |(original i).height| < iRadius Q :=
      (oldHeight i).trans_lt ((thresholds i).1.trans_le (min_le_right _ _))
    by_cases active : ∃ sign j, InLowerGoodHalf (A.test i) z sign j
    · obtain ⟨sign, j, lowerHalf⟩ := active
      have start : ((A.test i).geometry.room sign j).start < z.re := by
        rw [(A.test i).geometry.common_start]
        exact (A.test i).commonStart_lt_workingAnchor.trans_le (anchors i)
      have heightRadius : hμ.value z.re < iRadius Q := (thresholds i).1.trans_le (min_le_right _ _)
      have heightUnit : hμ.value z.re ≤ 1 := heightRadius.le.trans ((iRadius_le_half Q).trans (by norm_num))
      have pole : iScale Q * hμ.value z.re < Real.pi / 2 := by
        have hWidth := heightRadius.le.trans (iRadius_le_width Q)
        have compare := mul_le_mul_of_nonneg_left hWidth scalePositive.le
        linarith [iScale_mul_width Q, Real.pi_pos]
      let w := atHeight sign z.re (((A.test i).geometry.room sign j).good z.re)
      have wRe : w.re = z.re := atHeight_re _ _ _
      obtain ⟨_, _, _, ordered, auxHeight, gap, error⟩ := targets i sign j z start lowerHalf.1 lowerHalf.2 pole
      have oldTarget : ‖(original i).target - (fun l => ∑ a ∈ Finset.range (Q.matchOrder + 1),
          (Complex.I * ((original i).height : ℂ)) ^ a / (a.factorial : ℂ) * ((original i).jet a l : ℂ))‖ ≤
          H.constant * |(original i).height| ^ Q.errorOrder := by
        refine (pi_norm_le_iff_of_nonneg (mul_nonneg H.constant_positive.le (pow_nonneg (abs_nonneg _) _))).2 fun l => ?_
        simpa only [Pi.sub_apply, original, originalTrialDatum, hmatch, herr] using error z (.inl rfl) l
      have auxTarget (l : Fin n) : ‖(A.test i).ordinary.value w l - ∑ a ∈ Finset.range (Q.matchOrder + 1),
          (Complex.I * (w.im : ℂ)) ^ a / (a.factorial : ℂ) * ((original i).jet a l : ℂ)‖ ≤
          H.constant * |w.im| ^ (Q.errorOrder - 1) := by
        have bound := error w (.inr rfl) l
        calc
          _ ≤ H.constant * |w.im| ^ (R.taylorOrder + 1) := by
            simpa only [original, originalTrialDatum, hmatch] using bound
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (abs_nonneg _) (auxHeight.trans heightUnit) (by omega)) H.constant_positive.le
      obtain ⟨D, J, anchor, height, target, kept, goodValue, amplitude, rows, compareWindow⟩ :=
        interpolateTwo (original i) (bump i) w.im
        (bumpPositive i) (bumpLe i) hδ ordered.le (auxHeight.trans_lt ((thresholds i).1.trans_le (min_le_left _ _)))
        gap oldTarget ((A.test i).ordinary.value w) auxTarget
      have enclose : interpolationAmplitude D (bump i) ≤ ω.value z.re := by
        exact amplitude.trans ((mul_le_mul_of_nonneg_left (add_le_add (oldAmplitude i) auxHeight) factorPositive.le).trans
          (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (oldμ.nonnegative _) (hμ.nonnegative _))))
      refine ⟨D, J, anchor, height, target, fun a ha => kept a ha, enclose, ?_,
        originalAuxiliaryInterpolation_preservesAffine Q (A.test i).ordinary z w
          (nonreal i) (realRoom i) _ inRealDomain rows, ?_⟩
      · intro s l h
        have startCommon : (A.test i).geometry.commonStart < z.re := by
          simpa only [(A.test i).geometry.common_start] using start
        have eq := initialBand_lower_half_unique (A.test i).geometry (z := z) (s := sign) (t := s)
          (i := j) (j := l) startCommon lowerHalf h
        have h₁ := congrArg Prod.fst eq
        have h₂ := congrArg Prod.snd eq
        dsimp only at h₁ h₂
        subst s
        subst l
        have point : (z.re : ℂ) + Complex.I * w.im = w := by
          apply Complex.ext <;> simp [wRe]
        change J.test.value w = (A.test i).ordinary.value w
        change J.test.value ((z.re : ℂ) + Complex.I * w.im) = (A.test i).ordinary.value w at goodValue
        rwa [point] at goodValue
      · intro s l y r same inold primary radius unit width
        let room := (A.test i).geometry.room sign j
        have collar := room.collar_small z.re start
        have heightLarge : (3 / 4 : ℝ) * room.good z.re < signedHeight sign z := by
          have lower : room.good z.re - room.collarWidth z.re ≤ signedHeight sign z := lowerHalf.1
          linarith only [lower, collar.2]
        have signedPositive : 0 < signedHeight sign z :=
          (mul_pos (by norm_num) collar.1).trans heightLarge
        have oldAbs : |z.im| = signedHeight sign z := by
          have equality : |signedHeight sign z| = |z.im| := by
            cases sign <;> simp [signedHeight, lateralSign]
          exact equality.symm.trans (abs_of_pos signedPositive)
        have auxiliaryAbs : |w.im| = room.good z.re := by
          change |(atHeight sign z.re (room.good z.re)).im| = room.good z.re
          rw [atHeight_im]
          cases sign <;> simp [lateralSign, abs_of_pos collar.1]
        have auxWindow : |w.im| ≤ r := by
          change (4 / 3 : ℝ) * |z.im| ≤ r at primary
          linarith only [auxiliaryAbs, oldAbs, heightLarge, primary]
        have point : ((original i).anchor : ℂ) + Complex.I * y.im = y := by
          apply Complex.ext <;> simp [original, originalTrialDatum, same]
        have bound := compareWindow y.im r auxWindow radius unit width ((A.test i).ordinary.value y)
          (windowError i s l y same inold r radius unit)
        rw [point] at bound
        exact bound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (pow_nonneg ((abs_nonneg y.im).trans radius) _))
    · have hAmp : interpolationAmplitude (original i) (bump i) < iRadius Q :=
        (oldAmplitude i).trans_lt ((thresholds i).2.1.trans_le (min_le_right _ _))
      let J := iInterpolant Q (original i) (bumpPositive i) (bumpLe i) hRadius hAmp
      refine ⟨original i, J, rfl, rfl, rfl, fun _ _ => rfl, ?_, fun s l h => (active ⟨s, l, h⟩).elim,
        originalTrialInterpolant_affine Q (A.test i).ordinary z (nonreal i) (realRoom i) _
          inRealDomain (bumpPositive i) (bumpLe i) hRadius hAmp, ?_⟩
      · apply (oldAmplitude i).trans
        exact (le_add_of_nonneg_right (hμ.nonnegative _)).trans
          (le_mul_of_one_le_left (add_nonneg (oldμ.nonnegative _) (hμ.nonnegative _)) (by linarith))
      · intro s l y r same inold primary radius unit width
        have amplitudeLe : interpolationAmplitude (original i) (bump i) ≤ 1 :=
          hAmp.le.trans ((iRadius_le_half Q).trans (by norm_num))
        have xLe : iX Q (original i) (bump i) ≤ interpolationAmplitude (original i) (bump i) :=
          (le_add_of_nonneg_right (iY_nonneg (bumpPositive i) (bumpLe i) hRadius hAmp)).trans_eq
            (amplitude_eq Q (original i) (bump i)).symm
        have offset : bump i * ‖(original i).jet 0 - b‖ ≤ 1 :=
          ((le_add_of_nonneg_right (positiveJetSize_nonneg Q.matchOrder (original i).jet)).trans xLe).trans amplitudeLe
        have mass : iSize Q J.coefficient 0 0 ≤ coeffSum Q := by
          change iSize Q (iCoeff Q (original i) (bump i)) 0 0 ≤ _
          simpa only [iSize, norm_zero, add_zero] using
            (sum_iCoeff_le (bumpPositive i) (bumpLe i) hRadius hAmp).trans
              (mul_le_of_le_one_right (coeffSum_nonneg Q) (xLe.trans amplitudeLe))
        have baseBound : bumpConst (Q.matchOrder + 1) * bump i * ‖(original i).jet 0 - b‖ +
            basisConst Q.width (Q.matchOrder + 1) * iSize Q J.coefficient 0 0 ≤ initialBound := by
          rw [mul_assoc]
          exact add_le_add (mul_le_of_le_one_right (bumpConst_nonneg _) offset)
            (mul_le_mul_of_nonneg_left mass (basisConst_nonneg Q.width_positive _))
        have primaryHeight : |(original i).height| ≤ r := by
          change |z.im| ≤ r
          change (4 / 3 : ℝ) * |z.im| ≤ r at primary
          linarith only [primary, abs_nonneg z.im]
        have point : ((original i).anchor : ℂ) + Complex.I * y.im = y := by
          apply Complex.ext <;> simp [original, originalTrialDatum, same]
        have bound := lowerJetInterpolant_residual_on_vertical_window (original i) (bumpPositive i)
          (bumpLe i) (iConst_pos Q).le H.constant_positive.le (radius.trans_lt width)
          unit primaryHeight radius J ((A.test i).ordinary.value y) baseBound
          (windowError i s l y same inold r radius unit)
        rw [point] at bound
        have rnonnegative : 0 ≤ r := (abs_nonneg y.im).trans radius
        have weaken : r ^ (Q.errorOrder - 1) ≤ r ^ (Q.errorOrder - 3) :=
          pow_le_pow_of_le_one rnonnegative unit (by omega)
        exact bound.trans (mul_le_mul (le_max_right _ _) weaken (pow_nonneg rnonnegative _) Lnonnegative)
  choose data selected anchors' heights' values' jets' small' good' rows' window' using member
  let I : OrdinaryInterpolationFamilyInput S ι :=
    { datum := data
      bumpScale := bump
      bump_positive := bumpPositive
      bump_le := bumpLe
      height_small := fun i => by
        rw [heights' i]
        exact (oldHeight i).trans_lt ((thresholds i).1.trans_le (min_le_right _ _))
      amplitude_small := fun i => (small' i).trans_lt (thresholds i).2.2
      small := ω
      amplitude_bound := fun i => by rw [anchors' i]; exact small' i }
  exact ⟨I, selected, rfl, fun i => (le_max_right _ _).trans (late i),
    fun i => ⟨anchors' i, heights' i, values' i, jets' i⟩, good', rows', window'⟩

/-- With one set of constants chosen before the samples, the two-target
selection also controls the ordinary values on the vertical windows used
to compare the original contours.
Source: `04-calculus.tex:46–57,695–745,751–817`. -/
theorem initialAuxiliaryTrialSelection_on_vertical_window
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {C : RealFlagCoordinates F n b} {R : PacketRequest (m + 1) n k b} {ι : Type}
    (E : FlagChartExtension C) (A : ControlledPacketTests F b R ι) (rooms : FixedChartRooms E A.test)
    (H : OrdinaryTaylorControl A R.taylorOrder) (first : Fin (m + 1)) (room : OrdinaryRoom n b)
    (lower derivatives : ℕ) (order : lower + 6 ≤ R.taylorOrder) (μ : VanishingModulus) (floor : ℝ) :
    let Q := sourceAuxiliaryTrialRequest H room lower derivatives order
    ∃ (S : OrdinaryInterpolationScheme Q) (ω : VanishingModulus) (threshold : RateThreshold (m + 1)) (L : ℝ), 0 ≤ L ∧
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
          ∀ i, InitialTrialVerticalApproximation Q (A.test i) (points i) (selected i).test.value L := by
  obtain ⟨ω, threshold, L, nonnegative, shapes, select⟩ :=
    initialAuxiliaryTrialSelection_canonical_on_vertical_window E A rooms H first room
      lower derivatives order μ floor
  refine ⟨auxiliaryTrialScheme (sourceAuxiliaryTrialRequest H room lower derivatives order),
    ω, threshold, L, nonnegative, shapes, ?_⟩
  intro points anchors jets ready nonreal inRooms realRoom
  obtain ⟨I, selected, small, late, datum, good, _, window⟩ :=
    select points anchors jets ready nonreal inRooms realRoom
  exact ⟨I, selected, small, late, datum, good, window⟩

/-- A family uses one interpolation request, bound, vanishing modulus and
numerical threshold chosen before its samples. At an active entering collar
the selected test also takes the original value at the good point.
Source: `04-calculus.tex:46–57,695–745,751–817`. -/
theorem initialAuxiliaryTrialSelection
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {C : RealFlagCoordinates F n b} {R : PacketRequest (m + 1) n k b} {ι : Type}
    (E : FlagChartExtension C) (A : ControlledPacketTests F b R ι) (rooms : FixedChartRooms E A.test)
    (H : OrdinaryTaylorControl A R.taylorOrder) (first : Fin (m + 1)) (room : OrdinaryRoom n b)
    (lower derivatives : ℕ) (order : lower + 6 ≤ R.taylorOrder) (μ : VanishingModulus) (floor : ℝ) :
    let Q := sourceAuxiliaryTrialRequest H room lower derivatives order
    ∃ (S : OrdinaryInterpolationScheme Q) (ω : VanishingModulus) (threshold : RateThreshold (m + 1)),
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
          ∀ i sign j, InLowerGoodHalf (A.test i) (points i) sign j →
            let w := atHeight sign (points i).re (((A.test i).geometry.room sign j).good (points i).re)
            (selected i).test.value w = (A.test i).ordinary.value w := by
  obtain ⟨S, ω, threshold, L, _, shapes, select⟩ :=
    initialAuxiliaryTrialSelection_on_vertical_window E A rooms H first room lower derivatives order μ floor
  refine ⟨S, ω, threshold, shapes, ?_⟩
  intro points anchors jets ready nonreal inRooms realRoom
  obtain ⟨I, selected, small, late, values, good, _⟩ := select points anchors jets ready nonreal inRooms realRoom
  exact ⟨I, selected, small, late, values, good⟩

#print axioms initialAuxiliaryTrialSelection_canonical_on_vertical_window
#print axioms initialAuxiliaryTrialSelection_on_vertical_window
#print axioms initialAuxiliaryTrialSelection

end Hilbert16.FramePolynomial.ChartRoomAssembly
