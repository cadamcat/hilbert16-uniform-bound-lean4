import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalFlagSeed
import Hilbert16.CleanRoom.Calculus.CanonicalNativeChartTest
import Hilbert16.CleanRoom.Calculus.PreparedContourRegime
import Hilbert16.CleanRoom.Calculus.PreparedNativeAnalyticStrip
import Hilbert16.CleanRoom.Calculus.PreparedNativeBackgroundDisk
import Hilbert16.CleanRoom.Calculus.PreparedNativeContour
import Hilbert16.CleanRoom.Calculus.PreparedNativeContourFamily
import Hilbert16.CleanRoom.Calculus.PreparedNativeContourThresholds
import Hilbert16.CleanRoom.Calculus.PreparedNumericalSlack
import Hilbert16.CleanRoom.Calculus.ReferenceValuesAt
import Hilbert16.CleanRoom.Calculus.ServedBackgrounds
import Hilbert16.CleanRoom.Calculus.StripTrialBackground
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.CleanRoom.Calculus.TrialPathEstimates
import Hilbert16.CleanRoom.Calculus.TrialPointReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.TunedPathEstimates
import Hilbert16.CleanRoom.Calculus.TunedTrialColumn
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
/-! # A test of the initial chart at a trial point

One common numerical threshold serves the initial chart at every usable point of a reference family
with tuned free paths. The test starts just before the point, runs over the free path of its reference
member, carries the backgrounds of the chart along its own ordinary function, and has the point in its
own usable band.
Source: `02-flags.tex:289–364,581–697,729–835`; `04-calculus.tex:46–127,223–241,695–855,927–939`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.PackageProofs.RetainedContours
open scoped ContDiff Topology

variable {Tag : Type} {m n n₀ n₁ k : ℕ} {F : FlagSignature m k}
  {b : Space n} {b₀ : Space n₀} {b₁ : Space n₁}
  {C : RealFlagCoordinates F n b} {C₀ : PacketCore Tag F n₀ b₀}
  {W : PacketRequest m n k b} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}

/-- A test of the initial chart which serves one trial point.
Source: `02-flags.tex:581–697,729–774`; `04-calculus.tex:46–127,223–241,795–855`. -/
structure ServedMember (E : FlagChartExtension C) (core : PacketCore (FlagLift F) F n b)
    (W : PacketRequest m n k b) (old : FreePath F) (O : OrdinaryTest n b W.jetOrder) (lower : ℝ)
    (sign : Bool) (j : Fin m) (z : ℂ) (width weight constant bound sidePower : ℝ) (power : ℕ)
    (error : VanishingModulus) (passed : Set (Fin m)) where
  test : PacketTest F n b W
  evaluation : PacketFlagEvaluation core test
  background : Fin m → ControlledBackground W.taylorOrder
  ordinary : test.ordinary = O
  free_log : test.path.freeLog = old.freeLog
  anchor : test.path.anchor = old.anchor
  start : test.path.start = old.start
  rules : FollowsFreeRules test.path
  marks : test.path.uncappedAnchor = freeMarks old
  real : ∀ l, test.path.referenceLog (F.freeNode l) = old.referenceLog (F.freeNode l)
  started : lower ≤ test.geometry.commonStart
  before : test.geometry.commonStart < z.re
  values : ∀ l, test.path.referenceLog l z.re = old.referenceLog l z.re ∧ test.path.rate l z.re = old.rate l z.re
  usable : z ∈ usablePacketBand test sign j
  clear : ∀ p ∈ passed, (test.geometry.room sign p).good z.re + (test.geometry.room sign p).collarWidth z.re <
    signedHeight sign z
  constant_le : test.geometry.constant ≤ constant
  power_le : test.geometry.polylogPower ≤ power
  buffer_le : test.geometry.bufferPower ≤ 8
  error_eq : test.geometry.error = error
  weight_eq : test.geometry.sideWeight = weight
  epsilon_eq : test.geometry.epsilon = W.maximumJoinEpsilon
  side_power : test.geometry.sidePower = sidePower
  rooms : ChartTestRooms E test
  thin : ∀ σ i x, x ∈ (test.geometry.room σ i).domain → |x.im| < width / 2
  first : ∀ σ (i : Fin m), i.val = 0 → ∀ u, test.geometry.commonStart < u →
    (test.geometry.room σ i).lower u ≤ -(1 / (4 * test.path.rate i u))
  controls : ∀ l, (background l).reference = (fun t => (test.path.referenceBackground t l : ℂ)) ∧
    (background l).domain = {x | |x.im| < width / 2} ∧ (background l).constant ≤ bound ∧
    (background l).value = fun x => E.background (test.ordinary.value x) l
  real_background : ∀ (t : ℝ) l, (test.path.referenceBackground t l : ℂ) = E.background (O.value t) l
  lift : evaluation.lift = RootFrame.rootMark F old.freeLog
  real_lift : ∀ σ, ∀ x ∈ core.realDomain, evaluation.lift σ core.firstBand = core.realLift x

/-- One common threshold serves the initial chart at every usable point of every tuned family with a given common bound,
polylog exponent and floor of the anchors; the constant, the bound and the power of the served tests are fixed by these,
the box and the width before the family. Where the threshold is ready at the given lower end of the start, past the cut of
the member, the test starts there. The served path starts with the path of the member.
Source: `02-flags.tex:289–364,581–697,729–835`; `04-calculus.tex:46–127,223–241,695–855,927–939`. -/
theorem controlledFamily_servedMembers_uniform (anchors : PacketRegimeWitness C₀)
    (E : FlagChartExtension C) (core : PacketCore (FlagLift F) F n b) (supplies : RootFrame.SuppliesCanonically core E)
    {weight width sidePower : ℝ} (sideLow : 2 ≤ sidePower) (sideTop : sidePower ≤ 4)
    (weightLarge : 2 ≤ weight) (requested : W.minimumSideWeight ≤ weight)
    (dominance : ∀ r j, 0 < F.coefficient r j →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ weight)
    (positive : 0 < width) {K : Set (ComplexSpace n)} (compact : IsCompact K)
    (fit : K ⊆ E.domain ∩ W.ordinary.larger) (common : ℝ) (polylog : ℕ) (anchor : ℝ) :
    ∃ (constant bound : ℝ) (power : ℕ), ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι), 2 ≤ R₁.jetOrder →
      W.jetOrder + W.taylorOrder + 2 ≤ R₁.jetOrder + R₁.taylorOrder → 7 ≤ R₁.taylorOrder →
      (∀ a, TunedFreeRules (A.test a).path) → (∀ a, weight ≤ (A.test a).geometry.sideWeight) →
      ∀ inner : ℝ, inner < sidePower → (∀ a, (A.test a).geometry.sidePower ≤ inner) →
      (∀ a i, (A.test a).geometry.epsilon i ≤ W.maximumJoinEpsilon i / 4) →
      A.commonBound ≤ common → A.polylogBound ≤ polylog → A.anchorFloor ≤ anchor →
      ∃ (H : RateThreshold m) (error : VanishingModulus), CommonFar A H ∧
      ∀ a sign j z, z ∈ usablePacketBand (A.test a) sign j → 0 ≤ signedHeight sign z →
        H.Ready (A.test a).path z.re →
        ∀ (O : OrdinaryTest n b W.jetOrder) (lower : ℝ), O.domain = interpolationStrip width →
          MapsTo O.value (interpolationStrip width) K → (∀ u, O.real_reference u ∈ ball b E.radius) →
          lower < z.re → O.start ≤ lower → (A.test a).workingAnchor - R₁.backstep ≤ lower →
          (A.test a).path.anchor - W.backstep ≤ lower →
          (∀ l r, r ≤ 7 → realJet r (fun t : ℝ => E.background (O.value t) l) z.re =
            realJet r (fun t => ((A.test a).path.referenceBackground t l : ℂ)) z.re) →
          ∃ S : ServedMember E core W (A.test a).path O lower sign j z width weight constant bound sidePower power error
            {p | ((A.test a).geometry.room sign p).good z.re - ((A.test a).geometry.room sign p).collarWidth z.re <
              signedHeight sign z},
            (A.test a).workingAnchor - R₁.backstep < lower → H.Ready (A.test a).path lower →
              S.test.geometry.commonStart = lower := by
  have chartFit : K ⊆ E.domain := fit.trans inter_subset_left
  have half : 0 < width / 2 := half_pos positive
  let N := W.jetOrder + W.taylorOrder
  let J := N + 9
  obtain ⟨Mr, mrPositive, analytic⟩ := FlagChartExtension.nativeAnalyticStrip E J positive compact chartFit
  obtain ⟨Mc, mcPositive, complexBound⟩ := FlagChartExtension.background_bound_on_compact E compact chartFit
  let M := max Mr (max Mc (stripJetBound Mc width))
  have mPositive : 0 < M := mrPositive.trans_le (le_max_left _ _)
  obtain ⟨clock, Kpath, power, angular, exceptional, kPositive, estimatesAll⟩ :=
    controlledFamily_tunedPathEstimates_uniform (F := F) anchors mPositive half N common polylog anchor
  obtain ⟨minimum, minPositive, minSmall, minJoin⟩ :=
    nativeContour_joinFloor W.maximumJoinEpsilon W.maximumJoinEpsilon_positive
  obtain ⟨floor, contour⟩ := preparedNativeContour_with_joins m kPositive.le weightLarge requested
    minPositive minSmall sideLow sideTop power W.maximumJoinEpsilon W.maximumJoinEpsilon minJoin
    (fun _ => le_rfl) fun _ _ => rfl
  obtain ⟨floorR, regime⟩ := preparedContour_regime_of_logGapFloor m kPositive.le
    (zero_lt_two.trans_le weightLarge) minPositive power
  let large := max floor (max floorR (16 / width + 1))
  let bound := loweredBound J Mr width
  refine ⟨Kpath + 104, bound, power, fun {n₁ b₁ R₁ ι} A second orders depth tuned sides inner innerTop powers angles
    commonLe polylogLe anchorLe => ?_⟩
  obtain ⟨Hpath, commonPath, estimates⟩ := estimatesAll A second (by omega) tuned commonLe polylogLe anchorLe
  obtain ⟨Hcontour, gap, commonContour, numerical⟩ :=
    controlledFamily_preparedContourThresholds anchors A mPositive kPositive.le power large
  obtain ⟨errorClock, errors⟩ := nativeContour_errors_after angular (exceptional 8) gap
  let join := W.maximumJoinEpsilon
  have joinPositive : ∀ i, 0 < join i := W.maximumJoinEpsilon_positive
  obtain ⟨Hread, commonRead, reads⟩ := controlledFamily_trialReads A
    (add_nonneg (loweredBound_positive (J := J) positive mrPositive).le
      (loweredBound_positive (J := R₁.taylorOrder) positive A.commonBound_positive).le)
    (zero_le_two.trans weightLarge) innerTop sideTop sideLow half join joinPositive
  obtain ⟨Hlate, commonLate, late⟩ := controlledFamily_lateFloors A (Real.exp (max clock errorClock) + 1) one_pos
  obtain ⟨Hslack, commonSlack, slack⟩ := (commonPath.append commonContour).ready_with_left_slack
  refine ⟨⟨Hslack.comparisons ++ (Hread.comparisons ++ Hlate.comparisons)⟩,
    nativeContourError angular (exceptional 8) gap, commonSlack.append (commonRead.append commonLate), ?_⟩
  intro a sign j z usable upward ready O lower oDomain oRange realFit before afterO afterOld afterAnchor jets
  obtain ⟨readySlack, rest⟩ :=
    (RateThreshold.ready_append Hslack ⟨Hread.comparisons ++ Hlate.comparisons⟩).mp ready
  obtain ⟨readyRead, readyLate⟩ := (RateThreshold.ready_append Hread Hlate).mp rest
  have past : (A.test a).workingAnchor - R₁.backstep < z.re := afterOld.trans_lt before
  have oldStarted : (A.test a).path.start < z.re := (A.test a).path_backstep.trans_lt past
  have clockBefore : max clock errorClock < z.re := by
    have h := ((late a z.re oldStarted readyLate).2.1 (A.test a).path.smallestNode).1
    rw [(A.test a).path.smallest_log z.re oldStarted] at h
    exact Real.exp_lt_exp.mp (by linarith)
  -- the start: the trial start where the thresholds are ready there, else just before the point
  obtain ⟨s₀, s, cutS, s₀s, sz, lowS, clockS₀, errorS₀, run, atLower⟩ : ∃ s₀ s : ℝ,
      (A.test a).workingAnchor - R₁.backstep < s₀ ∧ s₀ < s ∧ s < z.re ∧ lower ≤ s ∧ clock < s₀ ∧
        errorClock < s₀ ∧ (∀ u, s₀ ≤ u →
          (⟨Hpath.comparisons ++ Hcontour.comparisons⟩ : RateThreshold m).Ready (A.test a).path u) ∧
        ((A.test a).workingAnchor - R₁.backstep < lower →
          (⟨Hslack.comparisons ++ (Hread.comparisons ++ Hlate.comparisons)⟩ : RateThreshold m).Ready
            (A.test a).path lower → s = lower) := by
    by_cases early : (A.test a).workingAnchor - R₁.backstep < lower ∧
      (⟨Hslack.comparisons ++ (Hread.comparisons ++ Hlate.comparisons)⟩ : RateThreshold m).Ready (A.test a).path lower
    · obtain ⟨cutL, readyL⟩ := early
      obtain ⟨slackL, restL⟩ :=
        (RateThreshold.ready_append Hslack ⟨Hread.comparisons ++ Hlate.comparisons⟩).mp readyL
      have lateL := ((RateThreshold.ready_append Hread Hlate).mp restL).2
      have startedL : (A.test a).path.start < lower := (A.test a).path_backstep.trans_lt cutL
      have clockL : max clock errorClock < lower := by
        have h := ((late a lower startedL lateL).2.1 (A.test a).path.smallestNode).1
        rw [(A.test a).path.smallest_log lower startedL] at h
        exact Real.exp_lt_exp.mp (by linarith)
      obtain ⟨s₀, cutS, lowS, sBefore, run⟩ := slack a (max clock errorClock) lower cutL clockL slackL
      exact ⟨s₀, lower, cutS, sBefore, before, le_rfl, (le_max_left _ _).trans_lt lowS,
        (le_max_right _ _).trans_lt lowS, run, fun _ _ => rfl⟩
    · obtain ⟨s₀, cutS, lowS, sBefore, run⟩ := slack a (max lower (max clock errorClock)) z.re past
        (max_lt before clockBefore) readySlack
      refine ⟨s₀, (s₀ + z.re) / 2, cutS, by linarith, by linarith, ?_,
        ((le_max_left _ _).trans (le_max_right _ _)).trans_lt lowS,
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt lowS, run, fun cutL readyL => (early ⟨cutL, readyL⟩).elim⟩
      have : lower < s₀ := (le_max_left _ _).trans_lt lowS
      linarith
  obtain ⟨P, D, native, whole, freeEq, startEq, anchorEq, markEq, rules, freeReal, dDomain, bg, _, bounds, realBound⟩ :=
    analytic O oDomain oRange realFit (FreePath.freeMarked (A.test a).path)
      (FreePath.freeMarked_tuned (tuned a)).follows
  have over : RunsOver (A.test a).path M (max N 2) P := runsOver_of_native positive freeEq startEq anchorEq markEq
    freeReal native (by omega) (fun l => ⟨(bounds l).1, (bounds l).2.2.1, (bounds l).2.2.2.trans (le_max_left _ _)⟩)
    (fun t l => ⟨(realBound t l).1.trans (le_max_left _ _), (realBound t l).2.trans (le_max_left _ _)⟩)
  have bgAt (z : ℂ) (l : Fin m) : D.background z l = E.background (O.value z) l := by rw [bg]
  have backgroundAnalytic (i : Fin m) : AnalyticOnNhd ℂ (fun z => D.background z i) D.domain := by
    intro x hx
    have onStrip : x ∈ interpolationStrip width := dDomain ▸ hx
    simp only [bgAt]
    exact (E.background_analytic i _ (chartFit (oRange onStrip))).comp (O.holomorphic x (oDomain.symm ▸ onStrip))
  have backgroundBound (x : ℂ) (hx : x ∈ D.domain) (i : Fin m) : ‖D.background x i‖ ≤ Mc := by
    rw [bgAt]
    exact complexBound _ (oRange (dDomain ▸ hx)) i
  have realBg (t : ℝ) (l : Fin m) : D.background t l = (P.referenceBackground t l : ℂ) :=
    (BandDetermination.nativeStrip_realBackground D native positive (fun i =>
      ⟨(bounds i).1, (bounds i).2.1, (bounds i).2.2.1⟩) t).self_of_nhds l
  have trial (u : ℝ) : TrialBackground P D u M (width / 2) :=
    (trialBackground_of_strip mcPositive.le positive dDomain backgroundAnalytic backgroundBound realBg u).mono
      ((le_max_right _ _).trans (le_max_right _ _))
  have startP : P.start = (A.test a).path.start := startEq
  have freeP : P.freeLog = (A.test a).path.freeLog := freeEq
  have anchorP : P.anchor = (A.test a).path.anchor := anchorEq
  have first : P.start ≤ s₀ := by rw [startP]; exact (A.test a).path_backstep.trans cutS.le
  have both (u : ℝ) (pastU : s₀ < u) := (RateThreshold.ready_append Hpath Hcontour).mp (run u pastU.le)
  obtain ⟨L, const, poly, ang, exc⟩ := estimates a P D s₀ (over.beyond s₀) whole cutS.le clockS₀.le
    (fun u pastU => (both u pastU).1) (fun u _ => trial u) (fun i => by
      obtain ⟨c, defect⟩ := strip_defect dDomain positive backgroundAnalytic i
      exact ⟨c, fun x hx thin => defect x s₀ hx thin⟩)
  have boundRe (u : ℝ) (i : Fin m) :
      |P.referenceBackground u i| ≤ M ∧ |deriv (fun t => P.referenceBackground t i) u| ≤ M := over.value u i
  have pay (u : ℝ) (pastU : s₀ < u) :=
    numerical a P u (cutS.trans pastU) (both u pastU).2 (first.trans_lt pastU) freeP (boundRe u)
  have errorBound (u : ℝ) (pastU : s₀ < u) := errors u (errorS₀.trans pastU)
  have floorLe : floor ≤ large := le_max_left _ _
  have floorRLe : floorR ≤ large := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨V, start, weightEq, constantEq, errorEq, epsilonEq, orderEq, powerEq, bufferEq, deep, logRegion⟩ :=
    contour L const.le poly.le s₀ s le_rfl s₀s (first.trans s₀s.le)
      (fun r j positive _ => dominance r j positive)
      (fun u pastU => ang.symm ▸ (errorBound u pastU).1)
      (fun u pastU i => floorLe.trans ((pay u pastU).1 i).1)
      (fun u pastU i j ordered => floorLe.trans ((pay u pastU).2 i j ordered).1)
      (fun u pastU i => ((pay u (s₀s.trans pastU)).1 i).2) gap
      (fun u pastU i j ordered => ((pay u pastU).2 i j ordered).2)
      (fun u pastU => by rw [ang, exc]; exact (errorBound u (s₀s.trans pastU)).2)
  have geometryDet : V.geometry.determination = fun _ _ => D := by
    funext σ j
    exact V.determination σ j
  have wide (i : Fin m) (u : ℝ) (pastU : s₀ < u) : 8 / width ≤ P.rate i u := by
    have level := ((pay u pastU).1 i).1
    have rate := (L.first_bounds i u pastU).1
    have budget : 16 / width + 1 ≤ large := (le_max_right _ _).trans (le_max_right _ _)
    have twice : 16 / width = 2 * (8 / width) := by ring
    rw [twice] at budget
    linarith only [budget.trans level, rate]
  have narrow (σ : Bool) (i : Fin m) (x : ℂ) (hx : x ∈ (V.geometry.room σ i).domain) : |x.im| < width / 2 := by
    have inRoom := V.broad_range σ i hx
    have size := wide i x.re inRoom.1
    have speed : 0 < P.rate i x.re := (L.positive i x.re inRoom.1).2
    have paid := (div_le_iff₀ positive).mp size
    have height : 4 / P.rate i x.re ≤ width / 2 := by
      apply (div_le_iff₀ speed).mpr
      linarith only [paid]
    exact inRoom.2.trans_le height
  have domainO : D.domain ⊆ O.domain := by rw [dDomain, oDomain]
  obtain ⟨G, det, startG, weightG, powerG, epsG, constantG, errorG, polyG, bufferG, shrinks, edgeG, T, path, evaluation,
    geometry, ordinary, _, rooms, lift, mark⟩ :=
    canonicalNativeChartTest (R := W) E core supplies P D V.geometry O rules geometryDet domainO
      (fun x hx => fit (oRange (oDomain ▸ hx))) (fun x _ => congrFun bg x) logRegion
      (by
        rw [anchorP, start]
        have := (A.test a).working_anchor_after_tuning
        linarith)
      (start.symm ▸ (afterO.trans lowS)) orderEq.ge V.side_weight V.epsilon_bound
      (by
        rw [V.side_power, bufferEq]
        norm_num
        linarith only [sideTop])
  have jets' (l : Fin m) (r : ℕ) (small : r ≤ 7) : realJet r (fun t => (P.referenceBackground t l : ℂ)) z.re =
      realJet r (fun t => ((A.test a).path.referenceBackground t l : ℂ)) z.re := by
    rw [← jets l r small]
    congr 1
    funext t
    rw [← realBg, bgAt]
  have startedP : P.start < z.re := startP ▸ oldStarted
  have valuesP := FreePath.log_rate_eq_at freeP oldStarted startedP
    (fun l => by
      have h := jets' l 0 (by norm_num)
      simpa only [realJet, Function.iterate_zero, id_eq, Complex.ofReal_inj] using h)
    (fun l => by
      have h := jets' l 1 (by norm_num)
      rw [congrFun (Hilbert16.ImplicitRoots.realJet_ofReal 1 _) z.re,
        congrFun (Hilbert16.ImplicitRoots.realJet_ofReal 1 _) z.re] at h
      simpa only [Complex.ofReal_inj, iteratedDeriv_one] using h)
  have readings := reads a sign j z usable readyRead (sides a) (powers a)
    (angles a) P D (fun x hx => by
      rw [dDomain]
      change |x.im| < width
      linarith) freeP (fun l => (valuesP l).2)
    (fun band x column inside thin l _ => controlledFamily_backgrounds_close A depth (by omega) positive native
      bounds a jets' sign band column inside thin l)
  have pastS : s₀ < z.re := s₀s.trans sz
  have regimeZ : Regime L Kpath power weight minimum z.re := regime L z.re pastS (ang.symm ▸ (errorBound z.re pastS).1)
    (fun i => floorRLe.trans ((pay z.re pastS).1 i).1)
    (fun i j ordered => floorRLe.trans ((pay z.re pastS).2 i j ordered).1)
  have epsG' : G.epsilon = join := epsG.trans epsilonEq
  have point := readings.usable upward L G det regimeZ const.le poly.le weightLarge (weightG.trans weightEq)
      (powerG.trans V.side_power) minPositive minSmall
      (fun i => by rw [epsG']; exact minJoin i)
      (by rw [startG, start]; exact sz)
      (by rw [errorG, errorEq, ang, exc]; exact ((errorBound z.re pastS).2.le.trans (by norm_num)))
      (fun i => by rw [epsG'])
  have lowerable (l : Fin m) := ControlledBackground.lower (native l) (show W.taylorOrder ≤ J by omega) positive
    (bounds l).2.2.2
  choose lowered loweredDomain loweredValue loweredReference loweredSmall using lowerable
  subst path
  obtain rfl := eq_of_heq geometry
  refine ⟨{
    test := T
    evaluation := evaluation
    background := lowered
    ordinary := ordinary
    free_log := freeP
    anchor := anchorP
    start := startP
    rules := rules
    marks := markEq
    real := freeReal
    started := by rw [startG, start]; exact lowS
    before := by rw [startG, start]; exact sz
    values := valuesP
    usable := point.1
    clear := point.2
    constant_le := (constantG.trans constantEq).le
    power_le := (polyG.trans powerEq).le
    buffer_le := by rw [bufferG, bufferEq]; decide
    error_eq := by rw [errorG, errorEq, ang, exc]
    weight_eq := weightG.trans weightEq
    epsilon_eq := epsG'
    side_power := powerG.trans V.side_power
    rooms := rooms
    thin := fun σ i x hx => narrow σ i x (shrinks σ i hx)
    first := fun σ i zero u late => by
      have lateV : V.geometry.commonStart < u := startG.symm.trans_lt late
      have fast : 0 < T.path.rate i u := V.geometry.rates_positive σ i u ((V.geometry.common_start σ i).trans_lt lateV)
      rw [edgeG σ i zero u lateV]
      refine max_le (deep σ i zero u (start.symm.trans_lt lateV)) (neg_le_neg ?_)
      exact one_div_le_one_div_of_le fast (by linarith)
    controls := fun l => ⟨(loweredReference l).trans (bounds l).2.2.1, ?_, loweredSmall l, ?_⟩
    real_background := fun t l => by rw [← realBg, bgAt]
    lift := lift.trans (congrArg _ freeP)
    real_lift := mark }, fun cutL readyL => ?_⟩
  · rw [loweredDomain, (bounds l).1, inter_self]
  · rw [loweredValue, (bounds l).2.1, bg, ordinary]
  · exact (startG.trans start).trans (atLower cutL readyL)


/-- One common threshold serves the initial chart at every usable point of a tuned family. Where the threshold is
ready at the given lower end of the start, past the cut of the member, the test starts there.
Source: `02-flags.tex:289–364,581–697,729–835`; `04-calculus.tex:46–127,223–241,695–855,927–939`. -/
theorem controlledFamily_servedMembers (anchors : PacketRegimeWitness C₀)
    (A : ControlledPacketTests F b₁ R₁ ι) (E : FlagChartExtension C)
    (core : PacketCore (FlagLift F) F n b) (supplies : RootFrame.SuppliesCanonically core E)
    (second : 2 ≤ R₁.jetOrder) (orders : W.jetOrder + W.taylorOrder + 2 ≤ R₁.jetOrder + R₁.taylorOrder)
    (depth : 7 ≤ R₁.taylorOrder)
    (tuned : ∀ a, TunedFreeRules (A.test a).path)
    {weight inner width : ℝ} (weightLarge : 2 ≤ weight) (requested : W.minimumSideWeight ≤ weight)
    (dominance : ∀ r j, 0 < F.coefficient r j →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ weight)
    (sides : ∀ a, weight ≤ (A.test a).geometry.sideWeight)
    (powers : ∀ a, (A.test a).geometry.sidePower ≤ inner) (innerTop : inner < 4)
    (angles : ∀ a i, (A.test a).geometry.epsilon i ≤ W.maximumJoinEpsilon i / 4)
    (positive : 0 < width) {K : Set (ComplexSpace n)} (compact : IsCompact K)
    (fit : K ⊆ E.domain ∩ W.ordinary.larger) :
    ∃ (H : RateThreshold m) (constant bound : ℝ) (power : ℕ) (error : VanishingModulus), CommonFar A H ∧
      ∀ a sign j z, z ∈ usablePacketBand (A.test a) sign j → 0 ≤ signedHeight sign z →
        H.Ready (A.test a).path z.re →
        ∀ (O : OrdinaryTest n b W.jetOrder) (lower : ℝ), O.domain = interpolationStrip width →
          MapsTo O.value (interpolationStrip width) K → (∀ u, O.real_reference u ∈ ball b E.radius) →
          lower < z.re → O.start ≤ lower → (A.test a).workingAnchor - R₁.backstep ≤ lower →
          (A.test a).path.anchor - W.backstep ≤ lower →
          (∀ l r, r ≤ 7 → realJet r (fun t : ℝ => E.background (O.value t) l) z.re =
            realJet r (fun t => ((A.test a).path.referenceBackground t l : ℂ)) z.re) →
          ∃ S : ServedMember E core W (A.test a).path O lower sign j z width weight constant bound 4 power error
            {p | ((A.test a).geometry.room sign p).good z.re - ((A.test a).geometry.room sign p).collarWidth z.re <
              signedHeight sign z},
            (A.test a).workingAnchor - R₁.backstep < lower → H.Ready (A.test a).path lower →
              S.test.geometry.commonStart = lower := by
  obtain ⟨constant, bound, power, uniform⟩ := controlledFamily_servedMembers_uniform anchors E core supplies (by norm_num) le_rfl
    weightLarge requested dominance positive compact fit A.commonBound A.polylogBound A.anchorFloor
  obtain ⟨H, error, common, serve⟩ := uniform A second orders depth tuned sides inner innerTop powers angles le_rfl le_rfl
    le_rfl
  exact ⟨H, constant, bound, power, error, common, serve⟩

#print axioms controlledFamily_servedMembers_uniform
#print axioms controlledFamily_servedMembers

end Hilbert16.CleanRoom
