import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalFlagSeed
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.EvaluationGrowth
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.PreparedNativeContour
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.RootGrowth
import Hilbert16.CleanRoom.Calculus.ServedMember
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.StripHardConstants
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.RequestRooms.AngularRooms
/-! # The initial chart serves its frame

The chart of a root certificate evaluates its backgrounds and logarithms on the trials at the points
of every controlled family with tuned free paths. The determination of a band is fixed by the free
logarithm alone. Its backgrounds are those of the extension at the ordinary part, with first derivatives bounded on
the box of the trials, so the logarithm of the band of every far trial grows at the input with one constant.
Source: `02-flags.tex:289–364,581–697,729–835`; `03-separation.tex:91–147`;
`04-calculus.tex:36–127,141–173,223–241,663–694,695–855,927–939`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open scoped ContDiff Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- A rate or gap expression reads the logarithms and the rates at its column only. -/
theorem RateGapExpression.eval_congr {e : RateExpression m} (shape : RateGapExpression e) {P Q : FreePath F}
    {u : ℝ} (same : ∀ l, Q.referenceLog l u = P.referenceLog l u ∧ Q.rate l u = P.rate l u) :
    e.eval Q u = e.eval P u := by
  rcases shape with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩ <;>
    simp only [RateExpression.eval, (same _).1, (same _).2]

/-- The initial chart serves its frame on the trials of every controlled family with tuned paths, from the start of the
trials on. One neighbourhood of the ordinary point serves every finite request, at the marks of the free paths. The
controls of the served families are fixed by those of the family, a compact box and the bounds of the strips, before the
family, apart from the flag error, which is fixed with the family, and the moduli of the small jets, which are those of
the strips. The first rooms reach below the real ray to a fixed part of the reciprocal of the rate.
Source: `04-calculus.tex:36–127,141–173,223–241,663–694,795–855,927–939`. -/
private theorem RootFrame.served_hardCore {K : PacketCore (FlagLift F) F n b} (h : RootFrame C K) {T₀ : Type}
    {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀} (anchors : PacketRegimeWitness C₀) :
    ∃ near : Set (ComplexSpace n), IsOpen near ∧ complexify b ∈ near ∧ ∃ depth : JointGrowth.RayDepth K,
      ∀ sidePower : ℝ, 2 ≤ sidePower → sidePower ≤ 4 → ∀ W : PacketRequest m n k b, ∃ side : ℝ, ∀ (controls : FamilyControls m) (box : Set (ComplexSpace n)),
        IsCompact box → box ⊆ near → box ⊆ W.ordinary.larger → ∀ strip : JointGrowth.StripBounds,
        ∃ served : FamilyControls m,
        ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
        9 + W.jetOrder + W.taylorOrder ≤ R₁.jetOrder → 9 + W.jetOrder + W.taylorOrder ≤ R₁.taylorOrder →
        A.WithinHard controls → (∀ i, TunedFreeRules (A.test i).path) →
        ∀ inner : ℝ, inner < sidePower → (∀ i, (A.test i).geometry.sidePower ≤ inner) → ∃ error : VanishingModulus,
        ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials K near' 7 A), X.box ⊆ box → X.tests.HasBounds strip →
          ∀ small : ℝ → VanishingModulus, (∀ L i j a, 0 < a → a ≤ W.jetOrder → ∀ u : ℝ, X.start i ≤ u →
            |u - (A.test i).path.anchor| ≤ L →
              ‖realJet a (fun v => (X.tests.reference i v j : ℂ)) u‖ ≤ (small L).value u) →
          (∀ i, (A.test i).path.anchor - W.backstep ≤ X.start i) →
          ∃ far : RateThreshold m, CommonFar A far ∧ ∃ D : ℝ, 0 < D ∧
            ∀ (κ : Type) (index : κ → ι),
              (∀ a, far.Ready (A.test (index a)).path (X.point (index a)).re) →
              ∃ S : FrameServing K (RootFrame.rootMark F) sidePower W (X.reindex index), JointGrowth.RoomBounds S side depth D ∧
                S.actual.WithinHard { served with error := error, smallJets := small } ∧
                (∀ a, (S.actual.test a).path.start ≤ (A.test (index a)).path.start) ∧
                ∀ a, (A.test (index a)).workingAnchor - R₁.backstep < X.start (index a) →
                  far.Ready (A.test (index a)).path (X.start (index a)) →
                  (S.actual.test a).geometry.commonStart = X.start (index a) := by
  classical
  obtain ⟨E, supplies, values, formula⟩ := RootFrame.extensionBackgrounds h
  let realPart : ComplexSpace n → Space n := fun z j => (z j).re
  have continuousReal : Continuous realPart := by fun_prop
  refine ⟨E.domain ∩ realPart ⁻¹' ball b E.radius,
    E.domain_open.inter (isOpen_ball.preimage continuousReal),
    ⟨E.ball_domain b (mem_ball_self E.radius_positive), ?_⟩,
    ⟨fun _ _ _ => 1, fun _ _ => continuousOn_const⟩, fun sidePower sideLow sideTop W => ?_⟩
  · change realPart (complexify b) ∈ ball b E.radius
    have : realPart (complexify b) = b := by funext j; simp [realPart, complexify]
    rw [this]
    exact mem_ball_self E.radius_positive
  obtain ⟨weight, weightLarge, requested, dominance⟩ := nativeContour_sideWeight F W.minimumSideWeight
  refine ⟨weight, fun controls box compact inside fit strip => ?_⟩
  have boxDomain : box ⊆ E.domain := inside.trans inter_subset_left
  by_cases wide : 0 < strip.width
  swap
  · refine ⟨controls, ?_⟩
    intro n₁ b₁ R₁ ι A _ _ _ _ _ _ _ _ _
    refine ⟨controls.error, ?_⟩
    intro near' X _ bounds _ _ _
    unfold StripTests.HasBounds at bounds
    exact absurd (show 0 < strip.width by rw [← bounds.1]; exact X.tests.width_positive) wide
  obtain ⟨constant, bound, power, serveAll⟩ := controlledFamily_servedMembers_uniform (W := W) anchors E K supplies
    sideLow sideTop weightLarge requested dominance wide compact (subset_inter boxDomain fit) controls.common controls.polylog
    controls.anchor
  obtain ⟨driftC, driftAll⟩ := exists_stripDriftWith (F := F) W strip.bound
  obtain ⟨taylorC, taylorAll⟩ := exists_stripTaylorWith (F := F) W W.taylorOrder strip.width strip.bound
  refine ⟨⟨max (1 + ∑ r ∈ Finset.range (W.jetOrder + 1), strip.jets r) (max (max bound 1) constant), power, 8,
    W.backstep, controls.anchor, ⟨weight, W.maximumJoinEpsilon⟩, controls.threshold, controls.error, controls.smallJets,
    controls.cap, JointGrowth.zeroModulus, 0, driftC, taylorC⟩, ?_⟩
  intro n₁ b₁ R₁ ι A sides joins jetOrder taylorOrder hasA tuned inner less powers
  obtain ⟨H, error, common, serve⟩ := serveAll A (by omega) (by omega) (by omega) tuned
    (fun a => sides.trans (A.test a).side_weight_guard) inner less powers
    (fun a i => ((A.test a).join_epsilon_guard i).trans (by linarith [joins i])) hasA.common hasA.polylog hasA.anchor
  refine ⟨error, ?_⟩
  intro near' X held bounds small smallX starts
  unfold StripTests.HasBounds at bounds
  obtain ⟨widthEq, boundLe, jetsLe⟩ := bounds
  have nearDomain : X.box ⊆ E.domain := held.trans boxDomain
  obtain ⟨D, D0, hD⟩ := extensionBackground_derivative_bound E X.box_compact nearDomain
  obtain ⟨U, errSmall⟩ := eventually_atTop.mp (error.tends_zero.eventually (eventually_le_nhds one_pos))
  obtain ⟨farU, commonU, clock⟩ := exists_commonFar_clock A U
  let own : RateThreshold m := rateGapThreshold A
  have ownCommon : CommonFar A own := fun _ mem => (rateGapThreshold_shape A mem).1
  let extra : RateThreshold m := ⟨(levelThreshold (m := m) 0 0 0).comparisons ++ farU.comparisons⟩
  have extraCommon : CommonFar A extra := (commonFar_levelThreshold A 0 0 0).append commonU
  refine ⟨⟨(⟨H.comparisons ++ own.comparisons⟩ : RateThreshold m).comparisons ++ extra.comparisons⟩,
    (common.append ownCommon).append extraCommon, 4, by norm_num, fun κ index ready => ?_⟩
  have outer (a : κ) := (RateThreshold.ready_append ⟨H.comparisons ++ own.comparisons⟩ extra).mp (ready a)
  -- the ordinary tests of the trials
  let O (i : ι) : OrdinaryTest n b W.jetOrder := X.tests.test W.jetOrder i
  have oDomain (i : ι) : (O i).domain = interpolationStrip X.tests.width := X.tests.test_domain _ i
  have oValue (i : ι) : (O i).value = X.tests.value i := X.tests.test_value _ i
  have oReference (i : ι) : (O i).real_reference = X.tests.reference i := X.tests.test_reference _ i
  have onStrip (t : ℝ) : (t : ℂ) ∈ interpolationStrip X.tests.width := by
    change |(t : ℂ).im| < X.tests.width
    simpa using X.tests.width_positive
  have oReal (i : ι) (t : ℝ) : (O i).value t = fun j => (X.tests.reference i t j : ℂ) := by
    rw [← oReference i]
    exact (O i).real_agreement t (oDomain i ▸ onStrip t)
  have oRange (i : ι) : MapsTo (O i).value (interpolationStrip X.tests.width) X.box := by
    rw [oValue i]; exact X.range i
  have oFit (i : ι) (t : ℝ) : (O i).real_reference t ∈ ball b E.radius := by
    have hit := (inside (held (oRange i (onStrip t)))).2
    change realPart ((O i).value t) ∈ ball b E.radius at hit
    rw [oReal i t] at hit
    rw [oReference i]
    simpa [realPart] using hit
  have oDomain' (i : ι) : (O i).domain = interpolationStrip strip.width := by rw [oDomain i, widthEq]
  have oRange' (i : ι) : MapsTo (O i).value (interpolationStrip strip.width) box := by
    rw [← widthEq]; exact (oRange i).mono_right held
  have chartReal (i : ι) (t : ℝ) (past : X.start i < t) (l : Fin m) :
      ((K.realBackgroundFunction (freePathInput (A.test i).path (X.tests.reference i) t) l : ℝ) : ℂ) =
        E.background ((O i).value t) l := by
    rw [values _ (X.real_room i t past) l, oReal i t]
    congr 1
    funext j
    simp [freePathInput]
  have jets (i : ι) (l : Fin m) (r : ℕ) (small : r ≤ 7) :
      realJet r (fun t : ℝ => E.background ((O i).value t) l) (X.point i).re =
        realJet r (fun t => ((A.test i).path.referenceBackground t l : ℂ)) (X.point i).re := by
    rw [← X.background_jets i l r small]
    have germ : (fun t : ℝ => E.background ((O i).value t) l) =ᶠ[𝓝 (X.point i).re]
        fun t : ℝ => ((K.realBackgroundFunction (freePathInput (A.test i).path (X.tests.reference i) t) l : ℝ) : ℂ) := by
      filter_upwards [eventually_gt_nhds (X.start_before i)] with t past
      exact (chartReal i t past l).symm
    simp only [realJet, ← iteratedDeriv_eq_iterate]
    exact germ.iteratedDeriv_eq r
  have both (a : κ) := (RateThreshold.ready_append H own).mp (outer a).1
  have members (a : κ) := serve (index a) (X.sign (index a)) (X.band (index a)) (X.point (index a))
    (X.usable (index a)) (X.upward (index a)) (both a).1 (O (index a)) (X.start (index a)) (oDomain' _)
    (oRange' _) (oFit _) (X.start_before _)
    ((X.tests.test_start _ (index a)).le.trans (X.tests_started (index a))) (X.start_after _) (starts _) (jets _)
  let S := fun a => Classical.choose (members a)
  have cut (a : κ) : X.start (index a) ≤ (S a).test.workingAnchor - W.backstep :=
    (S a).started.trans (S a).test.geometry_backstep.le
  have anchorAt : (fun a => (A.test (index a)).path.anchor) = fun a => (S a).test.path.anchor :=
    funext fun a => (S a).anchor.symm
  have thinS (a : κ) (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ ((S a).test.geometry.room sign j).domain) :
      |z.im| < (X.tests.reindex index).width / 2 := by
    change |z.im| < X.tests.width / 2
    rw [widthEq]
    exact (S a).thin sign j z hz
  obtain ⟨B, same, threshold, taylor, commonEq, polylogEq, bufferEq, anchorEq, smallEq, startEq, errorEq⟩ :=
    exists_stripFamily_bounds (R := W) (X.tests.reindex index)
    (fun a => (S a).test) (fun a => (S a).ordinary)
    (((X.slow.reindex index).later cut).slowAbout _)
    thinS (rateGapThreshold A) (fun _ h => (rateGapThreshold_shape A h).1)
    (fun _ h => rateGapThreshold_complete A h)
    (fun a => by rw [(S a).anchor]; exact A.anchor_floor (index a)) (fun a => (S a).rules)
    (capControl_of_free A.cap_control _ index (fun a => (S a).real)
      fun a => (X.start_after _).trans (cut a))
    (lt_max_of_lt_right one_pos : 0 < max bound 1) error
    (fun a => ⟨(S a).constant_le, (S a).power_le, (S a).buffer_le, fun u _ => by rw [(S a).error_eq]⟩)
    (fun a _ _ => (S a).background)
    (fun a sign j l => ⟨((S a).controls l).2.2.1.trans (le_max_left _ _), fun u => congrFun ((S a).controls l).1 u, fun z hz => by
      obtain ⟨_, domain, _, value⟩ := (S a).controls l
      refine ⟨by rw [domain]; exact (S a).thin sign j z hz, ?_⟩
      rw [value]
      exact ((S a).rooms.1 sign j z hz l).symm⟩)
    small (fun L a j r pos le u past near => smallX L (index a) j r pos le u ((cut a).trans past)
      (by rw [← (S a).anchor]; exact near))
  have input (a : κ) (t : ℝ) : packetRealSourcePath (S a).test t =
      freePathInput (A.test (index a)).path (X.tests.reference (index a)) t := by
    simp only [packetRealSourcePath, freePathInput, (S a).free_log, (S a).ordinary]
    rw [oReference]
  have late (a : κ) {t : ℝ} (past : (S a).test.workingAnchor - W.backstep < t) : X.start (index a) < t := by
    rw [← (S a).test.geometry_backstep] at past
    exact (S a).started.trans_lt past
  have testAt (a : κ) : B.test a = (S a).test := congrFun same a
  have seeds (a : κ) : ∃ e : PacketFlagEvaluation K (B.test a),
      e.lift = RootFrame.rootMark F (A.test (index a)).path.freeLog ∧
        ∀ σ, ∀ x ∈ K.realDomain, e.lift σ K.firstBand = K.realLift x := by
    rw [testAt]
    exact ⟨(S a).evaluation, (S a).lift, (S a).real_lift⟩
  choose seed lift realLift using seeds
  have withinS : B.WithinHard ⟨max (1 + ∑ r ∈ Finset.range (W.jetOrder + 1), strip.jets r)
      (max (max bound 1) constant), power, 8, W.backstep, controls.anchor, ⟨weight, W.maximumJoinEpsilon⟩,
      controls.threshold, error, small, controls.cap, JointGrowth.zeroModulus, 0, driftC, taylorC⟩ := by
    have stripBounds : (X.tests.reindex index).HasBounds strip := ⟨widthEq, boundLe, jetsLe⟩
    refine ⟨commonEq.le.trans (max_le_max (stripBounds.totalBound_le _) le_rfl), polylogEq.le, bufferEq.le,
      startEq.le, anchorEq.le.trans hasA.anchor, requested, fun a => ?_, fun e => ?_,
      fun u => le_of_eq (by rw [errorEq]), fun L u => le_of_eq (by rw [smallEq]), ?_, ?_, ?_⟩
    · rw [testAt]
      exact ⟨fun j => congrFun (S a).epsilon_eq j, (S a).weight_eq, (S a).rooms.2.1, (S a).rooms.2.2.1,
        (S a).rooms.2.2.2⟩
    · rw [threshold]
      exact (hasA.rates e).trans ⟨fun h => ⟨List.mem_filter.mpr ⟨h.1, decide_eq_true h.2⟩, h.2⟩,
        fun h => ⟨(rateGapThreshold_shape A h.1).2, h.2⟩⟩
    · rw [same]
      exact capControlWith_of_free hasA.cap (fun a => (S a).test) index (fun a => (S a).real)
        fun a => (X.start_after _).trans (cut a)
    · rw [same]
      exact driftAll (X.tests.reindex index) (fun a => (S a).test) (fun a => (S a).ordinary) thinS boundLe
    · rw [same]
      exact taylorAll (X.tests.reindex index) (fun a => (S a).test) (fun a => (S a).ordinary) thinS widthEq boundLe
  have startS (a : κ) : (B.test a).path.start ≤ (A.test (index a)).path.start := by
    rw [testAt]
    exact (S a).start.le
  refine ⟨{
    actual := B
    free_log := fun a => by rw [testAt]; exact (S a).free_log
    anchor := fun a => by rw [testAt]; exact (S a).anchor
    marks := fun a => by rw [testAt]; exact (S a).marks
    free_reference := fun a => by rw [testAt]; exact (S a).real
    joins := fun a => by rw [testAt]; exact (S a).epsilon_eq
    side_power := fun a => by rw [testAt]; exact (S a).side_power
    buffers := fun a => by rw [testAt]; exact (S a).buffer_le
    ordinary := fun a => by rw [testAt]; exact (S a).ordinary
    started := fun a => by rw [testAt]; exact (S a).started
    before := fun a => by rw [testAt]; exact (S a).before
    references := ?_
    logarithm_eq := fun a l => by rw [testAt]; exact ((S a).values l).1
    rate_eq := fun a l => by rw [testAt]; exact ((S a).values l).2
    usable := fun a => by rw [testAt]; exact (S a).usable
    clear := fun a p over => by rw [testAt]; exact (S a).clear p over
    ready := ?_
    angular := ?_
    taylor := taylor
    seed := seed
    lifts := lift
    real_lift := ?_
    growth := memberGrowthConstant F D
    growth_pos := memberGrowthConstant_pos F D0
    grows := ?_ }, ⟨fun a => ?_, fun a => ?_, fun _ _ _ => one_pos, fun a σ j zero u late => ?_⟩,
    withinS, startS, fun a cutA readyA => ?_⟩
  · intro a t past
    rw [testAt] at past ⊢
    have real := X.real_room (index a) t (late a past)
    rw [input]
    refine ⟨real, funext fun l => ?_⟩
    apply Complex.ofReal_injective
    rw [chartReal (index a) t (late a past) l]
    exact (S a).real_background t l
  · intro a e mem shape
    rw [testAt]
    change e.2 ≤ e.1.eval (S a).test.path (X.point (index a)).re
    rw [shape.eval_congr (S a).values]
    rw [threshold] at mem
    exact (both a).2 e mem
  · refine ⟨⟨weight, W.maximumJoinEpsilon⟩, requested, fun a => ?_⟩
    rw [testAt]
    exact ⟨fun j => congrFun (S a).epsilon_eq j, (S a).weight_eq, (S a).rooms.2.1, (S a).rooms.2.2.1,
      (S a).rooms.2.2.2⟩
  · intro a σ t past
    refine realLift a σ _ ?_
    rw [testAt] at past ⊢
    rw [input]
    exact X.real_room (index a) t (late a past)
  · intro a r
    have extraReady := (RateThreshold.ready_append (levelThreshold (m := m) 0 0 0) farU).mp (outer a).2
    have hz : X.point (index a) ∈ ((S a).test.geometry.room (X.sign (index a)) (X.band (index a))).domain :=
      (S a).usable.1
    have inputEq : (S a).test.input (X.point (index a)) = X.input (index a) := by
      simp only [PacketTest.input, FrameTrials.input, (S a).free_log, (S a).ordinary, oValue]
    have cutA : (A.test (index a)).workingAnchor - R₁.backstep < (X.point (index a)).re :=
      (X.start_after (index a)).trans_lt (X.start_before (index a))
    have errLe : (S a).test.geometry.error.value (X.point (index a)).re ≤ 1 := by
      rw [(S a).error_eq]
      exact errSmall _ (clock (index a) _ cutA extraReady.2)
    obtain ⟨-, lvlLog, lvlGap⟩ := levelThreshold_ready extraReady.1
    have f0 : 0 ≤ (A.test (index a)).path.referenceLog (X.band (index a)) (X.point (index a)).re := lvlLog _
    have ordered : ∀ l, X.band (index a) ≤ l → (A.test (index a)).path.referenceLog l (X.point (index a)).re ≤
        (A.test (index a)).path.referenceLog (X.band (index a)) (X.point (index a)).re := by
      intro l hl
      rcases hl.lt_or_eq with hl | hl
      · linarith [lvlGap _ _ hl]
      · rw [hl]
    have inBox : complexOrdinaryPart (X.input (index a)) ∈ X.box := by
      have strip : X.point (index a) ∈ interpolationStrip X.tests.width := by
        change |(X.point (index a)).im| < X.tests.width
        have thin := (S a).thin (X.sign (index a)) (X.band (index a)) (X.point (index a)) hz
        linarith [X.tests.width_positive, widthEq]
      have part : complexOrdinaryPart (X.input (index a)) = X.tests.value (index a) (X.point (index a)) := by
        funext j
        simp [complexOrdinaryPart, FrameTrials.input]
      rw [part]
      exact X.range (index a) strip
    have bg : ∀ l, X.band (index a) ≤ l →
        ∀ r : RepresentativeAt (K.background (X.sign (index a)) (X.band (index a)) l)
          (RootFrame.rootMark F (A.test (index a)).path.freeLog (X.sign (index a)) (X.band (index a)))
          (X.input (index a)),
        ∀ v : ComplexSpace (n + k), (∀ l', F.freeNode l' < X.band (index a) → v (Fin.natAdd n l') = 0) →
          ‖fderiv ℝ ((K.background (X.sign (index a)) (X.band (index a)) l).value r.representative)
            (X.input (index a)) v‖ ≤ D * ‖v‖ := by
      intro l _ r v _
      rw [formula (X.sign (index a)) (X.band (index a)) l r.representative]
      exact hD l (X.input (index a)) inBox v
    exact flagEvaluation_growth (S a).evaluation (by rw [(S a).lift]) hz inputEq
      (g := fun l => (A.test (index a)).path.referenceLog l (X.point (index a)).re) (fun l => ((S a).values l).1)
      errLe D0 bg f0 ordered r
  · change (B.test a).geometry.sideWeight ≤ weight
    rw [testAt]
    exact (S a).weight_eq.le
  · change (B.test a).geometry.bufferPower ≤ 8
    rw [testAt]
    exact (S a).buffer_le
  · change (B.test a).geometry.commonStart < u at late
    change ((B.test a).geometry.room σ j).lower u ≤ -(min (1 / (B.test a).path.rate j u) 1 / 4)
    rw [testAt] at late ⊢
    refine ((S a).first σ j zero u late).trans (neg_le_neg ?_)
    rw [show 1 / (4 * (S a).test.path.rate j u) = 1 / (S a).test.path.rate j u / 4 by rw [mul_comm, ← div_div]]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  · change (B.test a).geometry.commonStart = X.start (index a)
    rw [testAt]
    exact Classical.choose_spec (members a) cutA
      ((RateThreshold.ready_append H own).mp ((RateThreshold.ready_append _ extra).mp readyA).1).1

/-- The initial chart serves its frame on the trials of every controlled family with explicit paths. One neighbourhood of
the ordinary point serves every finite request, at the marks of the free paths. The first rooms reach below the real ray
to a fixed part of the reciprocal of the rate.
Source: `04-calculus.tex:36–127,141–173,223–241,663–694,795–855,927–939`. -/
theorem RootFrame.served_inOneRoomAtPowers {K : PacketCore (FlagLift F) F n b} (h : RootFrame C K) {T₀ : Type} {n₀ : ℕ}
    {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀} (anchors : PacketRegimeWitness C₀) :
    ∃ near : Set (ComplexSpace n), IsOpen near ∧ complexify b ∈ near ∧ ∃ depth : JointGrowth.RayDepth K,
      ∀ sidePower : ℝ, 2 ≤ sidePower → sidePower ≤ 4 → ∀ W : PacketRequest m n k b,
        JointGrowth.ServesRoomsWith K (RootFrame.rootMark F) 7 sidePower near depth (9 + W.jetOrder + W.taylorOrder) W := by
  obtain ⟨near, opened, contains, depth, core⟩ := h.served_hardCore anchors
  refine ⟨near, opened, contains, depth, fun power low high W => ⟨0, le_rfl, fun W' same _ => ?_⟩⟩
  -- the root serves every request with no lead, so the lead is the same on the class of the request
  obtain ⟨side, serve⟩ := core power low high W'
  have jetsSame : W'.jetOrder = W.jetOrder := same.jetOrder
  have taylorSame : W'.taylorOrder = W.taylorOrder := same.taylorOrder
  rw [jetsSame, taylorSame] at serve
  refine ⟨side, ?_⟩
  intro n₁ b₁ R₁ ι A sides joins jetOrder taylorOrder angular tuned inner less powers near' X held fit starts
  obtain ⟨controls, within⟩ := Hilbert16.Blueprint.ControlledPacketTests.exists_hard angular
  obtain ⟨served, serve'⟩ := serve controls X.box X.box_compact held fit X.tests.bounds
  obtain ⟨error, members'⟩ := serve' A sides joins jetOrder taylorOrder within (fun i => (tuned i).tuned) inner less
    powers
  choose small bound using fun L : ℝ => (X.slow.slowAbout fun i => (A.test i).path.anchor).window W.jetOrder L
  obtain ⟨far, common, D, D0, members⟩ := members' X subset_rfl X.tests.hasBounds small bound starts
  refine ⟨far, common, D, D0, fun κ index ready => ?_⟩
  obtain ⟨S, rooms, -, path, start⟩ := members κ index fun a => (ready a).ready
  exact ⟨S, rooms, path, fun step le a leads => start a (by linarith [leads.1]) leads.2.2.1⟩

/-- The initial chart serves its frame at side power four in one ordinary neighbourhood. -/
theorem RootFrame.served_inOneRoom {K : PacketCore (FlagLift F) F n b} (h : RootFrame C K) {T₀ : Type} {n₀ : ℕ}
    {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀} (anchors : PacketRegimeWitness C₀) :
    ∃ near : Set (ComplexSpace n), IsOpen near ∧ complexify b ∈ near ∧ ∃ depth : JointGrowth.RayDepth K,
      ∀ W : PacketRequest m n k b,
        JointGrowth.ServesRoomsWith K (RootFrame.rootMark F) 7 4 near depth (9 + W.jetOrder + W.taylorOrder) W := by
  obtain ⟨near, opened, contains, depth, serves⟩ := h.served_inOneRoomAtPowers anchors
  exact ⟨near, opened, contains, depth, serves 4 (by norm_num) le_rfl⟩

/-- The initial chart serves its frame with the controls of the served families: for the controls of a family, a compact
box and the bounds of the strips, the controls of the served families are fixed before the family apart from their flag
error, their paths start no later than those of the family, and they are served from the start of the trials on, with
no lead. Source: `04-calculus.tex:36–127,141–173,223–241,663–694,795–855,927–939`. -/
theorem RootFrame.served_controlledRooms {K : PacketCore (FlagLift F) F n b} (h : RootFrame C K) {T₀ : Type}
    {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀} (anchors : PacketRegimeWitness C₀) :
    ∃ near : Set (ComplexSpace n), IsOpen near ∧ complexify b ∈ near ∧ ∃ depth : JointGrowth.RayDepth K,
      ∀ W : PacketRequest m n k b, JointGrowth.ServesControlledRoomsWith K (RootFrame.rootMark F) 7 4 near depth
        (9 + W.jetOrder + W.taylorOrder) W := by
  obtain ⟨near, opened, contains, depth, core⟩ := h.served_hardCore anchors
  refine ⟨near, opened, contains, depth, fun W => ⟨0, le_rfl, fun W' same _ => ?_⟩⟩
  obtain ⟨side, serve⟩ := core 4 (by norm_num) le_rfl W'
  have jetsSame : W'.jetOrder = W.jetOrder := same.jetOrder
  have taylorSame : W'.taylorOrder = W.taylorOrder := same.taylorOrder
  rw [jetsSame, taylorSame] at serve
  refine ⟨side, fun controls box compact inside fit strip => ?_⟩
  obtain ⟨served, serve'⟩ := serve controls box compact inside fit strip
  refine ⟨{ served with smallJets := fun _ => sumModulus strip.slow W.jetOrder }, ?_⟩
  intro n₁ b₁ R₁ ι A sides joins jetOrder taylorOrder within tuned inner less powers
  obtain ⟨error, members'⟩ := serve' A sides joins jetOrder taylorOrder within.hard tuned inner less powers
  refine ⟨error, ?_⟩
  intro near' X held bounds slow starts
  obtain ⟨far, common, D, D0, members⟩ := members' X held bounds (fun _ => sumModulus strip.slow W.jetOrder)
    (fun _ i j a positive le u _ _ => (slow a positive i j u).trans (le_sumModulus strip.slow le u)) starts
  refine ⟨far, common, D, D0, fun κ index ready => ?_⟩
  obtain ⟨S, rooms, controlled, startS, start⟩ := members κ index fun a => (ready a).ready
  refine ⟨S, rooms, controlled, startS, fun step le a leads => ?_⟩
  exact start a (by linarith [leads.1]) leads.2.2.1

/-- The initial chart serves its frame.
Source: `04-calculus.tex:36–127,141–173,223–241,663–694,795–855,927–939`. -/
theorem RootFrame.chartFrameServed {K : PacketCore Tag F n b} (h : RootFrame C K) {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀}
    {C₀ : PacketCore T₀ F n₀ b₀} (anchors : PacketRegimeWitness C₀) : ChartFrameServed K := by
  have tag := h.1
  subst tag
  obtain ⟨_, _, _, _, _, real⟩ := id h
  obtain ⟨near, opened, contains, _, serves⟩ := h.served_inOneRoomAtPowers anchors
  refine ⟨RootFrame.rootMark F, 7, 4, by norm_num,
    fun p low high => OrderCeilings.of_ceiling (fun _ => 1) (fun _ => one_pos) fun W _ => ?_,
    fun φ sign x hx => ?_⟩
  · exact (serves p low.le high W).servesFrameAt opened contains
  · show (if K.firstBand.val = 0 then none else _) = _
    rw [if_pos K.firstBand_zero, eq_of_heq (real x hx)]

/-- The chart of every root certificate serves its frame.
Source: `04-calculus.tex:36–127,663–694,1107–1144`. -/
theorem RootCertificate.chartFrameServed {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
    (source : RootCertificate P A) : ChartFrameServed P.core := by
  obtain ⟨_, C, _, _, _, _, frame, _⟩ := source
  exact RootFrame.chartFrameServed frame A

#print axioms RootFrame.served_inOneRoomAtPowers
#print axioms RootFrame.served_inOneRoom
#print axioms RootFrame.served_controlledRooms
#print axioms RootFrame.chartFrameServed
#print axioms RootCertificate.chartFrameServed

end Hilbert16.CleanRoom
