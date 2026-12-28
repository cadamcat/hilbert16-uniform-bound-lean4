import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialSelectedChartBackgrounds
import Hilbert16.ChartRoomContinuation.InitialSelectedOrdinaryControls
import Hilbert16.OneRateLayers.PathSupply.Pending.StandardThreshold
import Hilbert16.OneRateLayers.PathSupply.SeedKinds
/-! # Common controls of the selected initial chart packets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

/-- Uniform ordinary, angular and background bounds can be chosen before the
selected chart paths. The old cap control transfers through agreement of the
free references and rates on the original forward range. Positive logarithms,
rates and gaps at the working columns pay the standard numerical comparisons there.
Source: `02-flags.tex:305–322,470–492,793–830`,
`03-separation.tex:91–112` and `04-calculus.tex:46–77,751–786`. -/
theorem initialSelectedControlledFamily_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R₀ R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R₀ ι)
    {Q : OrdinaryInterpolationRequest n b} (S : OrdinaryInterpolationScheme Q)
    (amplitudes : VanishingModulus) (order : R.jetOrder ≤ Q.derivativeOrder)
    (width : Q.width = 1) {compactRange : Set (ComplexSpace n)}
    (compact : IsCompact compactRange) (inside : compactRange ⊆ E.domain)
    (geometryCap : ℝ) (geometryError : VanishingModulus) (polylog buffer : ℕ) :
    ∃ K : ComplexPathLiftControl,
      ∀ (I : OrdinaryInterpolationFamilyInput S ι), I.small = amplitudes →
      ∀ (selected : ∀ i, LowerJetInterpolant Q (I.datum i) S.scale (I.bumpScale i) S.constant)
        (test : ι → PacketTest F n b R),
        (∀ i, (test i).ordinary.value = (selected i).test.value ∧
          (test i).ordinary.real_reference = (selected i).test.real_reference ∧
          (test i).ordinary.domain = (selected i).test.domain ∧ (test i).ordinary.halfWidth = Q.width) →
        (∀ i, ChartTestRooms E (test i)) →
        (∀ i, Set.MapsTo (selected i).test.value (interpolationStrip 1) compactRange) →
        (∀ i u, (test i).path.start < u → ∀ l,
          ((test i).path.referenceBackground u l : ℂ) = E.background ((test i).ordinary.value u) l) →
        (∀ i, FollowsFreeRules (test i).path) →
        (∀ i, (test i).path.anchor = (A.test i).path.anchor) →
        (∀ i l u, (A.test i).workingAnchor - R₀.backstep ≤ u →
          (test i).path.referenceLog (F.freeNode l) u = (A.test i).path.referenceLog (F.freeNode l) u ∧
          (test i).path.rate (F.freeNode l) u = (A.test i).path.rate (F.freeNode l) u) →
        (∀ i, (A.test i).workingAnchor - R₀.backstep ≤ (test i).workingAnchor - R.backstep) →
        (∀ i, (test i).geometry.constant ≤ geometryCap ∧ (test i).geometry.error = geometryError ∧
          (test i).geometry.polylogPower ≤ polylog ∧ (test i).geometry.bufferPower ≤ buffer) →
        (∀ i u, (test i).geometry.commonStart < u → (test i).geometry.error.value u ≤ 1 / 100) →
        (∀ i j u, (test i).geometry.commonStart < u → 4 < (test i).path.rate j u) →
        (∀ i j l, j < l → (test i).path.referenceLog l (test i).workingAnchor ≤
          (test i).path.referenceLog j (test i).workingAnchor) →
        ∃ B : ControlledPacketTests F b R ι, B.test = test ∧
          B.commonBound = K.constant ∧ B.smallJets = K.smallJets ∧ B.geometry_error = K.geometryError ∧
          B.polylogBound = K.polylogPower ∧ B.bufferBound = K.bufferPower ∧
          ∀ i, B.threshold.Ready (B.test i).path (B.test i).workingAnchor := by
  obtain ⟨ordinaryBound, small, ordinaryPositive, ordinary⟩ :=
    initialSelectedOrdinary_controls S amplitudes order buffer
  obtain ⟨backgroundBound, _, backgrounds⟩ := initialSelectedChart_backgrounds E (R := R) compact inside
  obtain ⟨baseline, logarithms, speeds, gaps, speedGaps, kinds⟩ := exists_standardThreshold m
  let threshold : RateThreshold m := ⟨baseline.comparisons.map fun e => (e.1, 0)⟩
  have standard (e : RateExpression m × ℝ) (he : e ∈ threshold.comparisons) :
      StandardKind e.1 ∧ e.2 = 0 := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact ⟨kinds x hx, rfl⟩
  have comparison (e : RateExpression m)
      (member : ∃ t ∈ baseline.comparisons, t.1 = e) :
      ∃ t ∈ threshold.comparisons, t.1 = e := by
    obtain ⟨t, ht, eq⟩ := member
    exact ⟨(t.1, 0), List.mem_map.mpr ⟨t, ht, rfl⟩, eq⟩
  let K : ComplexPathLiftControl := {
    constant := max ordinaryBound (max backgroundBound geometryCap)
    constant_positive := ordinaryPositive.trans_le (le_max_left _ _)
    smallJets := fun _ => small
    geometryError := geometryError
    polylogPower := polylog
    bufferPower := buffer }
  refine ⟨K, ?_⟩
  intro I amplitudesEq selected test matching rooms range reference rules anchors refs cuts geometry error rate ordered
  obtain ⟨strip, roomWidth, jet, jetSmall, returns, growth, drift, ordinaryTaylor⟩ :=
    ordinary I amplitudesEq selected test matching (fun i => (geometry i).2.2.2)
  have domains (i : ι) : (test i).ordinary.domain = interpolationStrip 1 := by
    rw [(matching i).2.2.1, (selected i).domain, width]
  obtain ⟨bg, bgDomain, bgValue, bgReference, bgBound⟩ :=
    backgrounds test rooms domains (fun i => (matching i).1.symm ▸ range i) reference error rate
  have capControl : FamilyCapControl test := by
    intro d e c adjacent order child run ε positive
    obtain ⟨U, old⟩ := A.cap_control d e c adjacent order child run ε positive
    obtain ⟨se, rfl⟩ := run e le_rfl order.le
    obtain ⟨sc, rfl⟩ := run c order.le le_rfl
    refine ⟨U, fun i u late forward => ?_⟩
    have oldForward := (cuts i).trans forward
    obtain ⟨logE, rateE⟩ := refs i se u oldForward
    obtain ⟨logC, rateC⟩ := refs i sc u oldForward
    simpa only [logE, rateE, logC, rateC] using old i u late oldForward
  have diverges (i : ι) (e : RateExpression m × ℝ) (he : e ∈ threshold.comparisons) :
      Tendsto (e.1.eval (test i).path) atTop atTop := by
    let G := (test i).geometry
    rcases (standard e he).1 with ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, l, jl, h⟩ | ⟨j, l, jl, h⟩
    · rw [h]; exact G.reference_diverges j
    · rw [h]; exact G.rate_diverges j
    · rw [h]
      simpa only [RateExpression.eval, neg_one_mul, sub_eq_add_neg] using G.gap_diverges j l jl
    · rw [h]
      apply tendsto_atTop_mono' _ ?_ ((G.gap_diverges j l jl).atTop_div_const G.constant_positive)
      filter_upwards [eventually_gt_atTop (G.room true j).start] with u hu
      simpa only [RateExpression.eval, neg_one_mul, sub_eq_add_neg]
        using (G.real_gap_bounds true j j l u hu jl).1
  let B : ControlledPacketTests F b R ι := {
    test := test
    ordinary_forward_strip := fun i z _ _ => strip i z
    ordinary_room_width := roomWidth
    startFloor := R.backstep
    start_floor := fun i sign j _ => by
      rw [(test i).geometry.common_start, (test i).geometry_backstep]
      exact sub_le_sub_right (test i).working_anchor_after_tuning _
    anchorFloor := A.anchorFloor
    anchor_floor := fun i => (anchors i).symm ▸ A.anchor_floor i
    polylogBound := polylog
    polylog_bound := fun i => (geometry i).2.2.1
    bufferBound := buffer
    buffer_bound := fun i => (geometry i).2.2.2
    free_rules := rules
    cap_control := capControl
    commonBound := K.constant
    commonBound_positive := K.constant_positive
    smallJets := K.smallJets
    threshold := threshold
    logarithm_comparisons := fun j => comparison _ (logarithms j)
    speed_comparisons := fun j => comparison _ (speeds j)
    gap_comparisons := fun j l h => comparison _ (gaps j l h)
    speed_gap_comparisons := fun j l h => comparison _ (speedGaps j l h)
    comparisons_diverge := diverges
    ordinary_jet_bound := fun i j a ha u _ _ => (jet i j a u ha).trans (le_max_left _ _)
    positive_jet_small := fun _ i j a ha ho u _ _ _ => jetSmall i j a u ha ho
    backgroundControl := fun i _ _ l => bg i l
    background_domain := fun i sign j l _ hz => bgDomain i sign j l hz.1
    background_value := bgValue
    background_reference := fun i _ _ => bgReference i
    background_bound := fun i _ _ l => (bgBound i l).trans ((le_max_left _ _).trans (le_max_right _ _))
    geometry_bound := fun i => (geometry i).1.trans ((le_max_right _ _).trans (le_max_right _ _))
    geometry_error := geometryError
    geometry_error_bound := fun i u _ => by rw [(geometry i).2.1]
    individual_return := returns
    ordinary_room_growth := growth threshold
    ordinary_room_drift := drift
    ordinary_derivative_taylor := ordinaryTaylor }
  refine ⟨B, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i e he
  let T := test i
  have past (j : Fin m) : (T.geometry.room true j).start < T.workingAnchor :=
    (T.geometry.common_start true j).trans_lt T.commonStart_lt_workingAnchor
  change e.2 ≤ e.1.eval T.path T.workingAnchor
  rw [(standard e he).2]
  rcases (standard e he).1 with ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, l, jl, h⟩ | ⟨j, l, jl, h⟩
  · rw [h]
    exact zero_le_one.trans (T.geometry.reference_positive true j j _ (past j)).le
  · rw [h]
    exact (T.geometry.rates_positive true j _ (past j)).le
  · rw [h]
    simpa only [RateExpression.eval, neg_one_mul, sub_eq_add_neg] using sub_nonneg.mpr (ordered i j l jl)
  · rw [h]
    simpa only [RateExpression.eval, neg_one_mul, sub_eq_add_neg]
      using sub_nonneg.mpr (T.geometry.real_rate_order true j j l _ (past j) jl).le

#print axioms initialSelectedControlledFamily_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
