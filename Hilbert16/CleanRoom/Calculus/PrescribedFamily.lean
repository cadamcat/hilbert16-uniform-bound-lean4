import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.HolomorphicDetermination
import Hilbert16.CleanRoom.Calculus.PreparedNativeContour
import Hilbert16.CleanRoom.Calculus.PreparedNativeContourThresholds
import Hilbert16.CleanRoom.Calculus.PreparedNativeRealTransfer
import Hilbert16.CleanRoom.Calculus.PreparedNumericalSlack
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.ServedBackgrounds
import Hilbert16.CleanRoom.Calculus.ServedMember
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.StripTrialBackground
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.CleanRoom.Calculus.TrialPathEstimates
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.TunedPathEstimates
import Hilbert16.CleanRoom.Calculus.TunedTrialColumn
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
import Hilbert16.RequestRooms.AngularRooms
/-! # A controlled family with prescribed backgrounds at far real points

The free paths of a controlled family with tuned caps carry any bounded holomorphic backgrounds on a
fixed strip. At every real column beyond one common threshold of the given family there is a test on
the same free path with the prescribed backgrounds and any ordinary function of the strip, which
starts just before the column. All these tests form one controlled family, and its numerical
comparisons at the columns are paid by those of the given family.
The rooms read the free paths through one property, the path estimates of a fixed order for all bounded
holomorphic backgrounds on the strip. The finite jets of the given family pay it up to their order.
Source: `02-flags.tex:289–364,581–697,729–835`; `04-calculus.tex:46–77,675–687,795–812`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.PackageProofs.RetainedContours
open Hilbert16.PackageProofs.PathEstimates
open scoped ContDiff Topology

variable {Tag : Type} {m n n₀ n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {b₁ : Space n₁}
  {C₀ : PacketCore Tag F n₀ b₀} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}

/-- A test on the free path of a member with prescribed backgrounds, which has one real point in its
first bands. Source: `02-flags.tex:289–364,581–697`; `04-calculus.tex:46–57,675–687`. -/
structure PrescribedMember (W : PacketRequest m n k b) (old : FreePath F) (O : OrdinaryTest n b W.jetOrder)
    (g : ℂ → ComplexSpace m) (lower time width weight constant bound : ℝ) (power : ℕ) (error : VanishingModulus) where
  test : PacketTest F n b W
  background : Fin m → ControlledBackground W.taylorOrder
  ordinary : test.ordinary = O
  free_log : test.path.freeLog = old.freeLog
  anchor : test.path.anchor = old.anchor
  path_start : test.path.start = old.start
  marks : test.path.uncappedAnchor = freeMarks old
  tuned : TunedFreeRules test.path
  real : ∀ l, test.path.referenceLog (F.freeNode l) = old.referenceLog (F.freeNode l)
  started : lower ≤ test.geometry.commonStart
  before : test.geometry.commonStart < time
  usable : ∀ σ (j : Fin m), j.val = 0 → (time : ℂ) ∈ usablePacketBand test σ j
  prescribed : ∀ (t : ℝ) l, (test.path.referenceBackground t l : ℂ) = g t l
  bounded : ∀ t l, |test.path.referenceBackground t l| ≤ bound ∧
    |deriv (fun u => test.path.referenceBackground u l) t| ≤ bound
  side_power : test.geometry.sidePower = 2
  constant_le : test.geometry.constant ≤ constant
  power_le : test.geometry.polylogPower ≤ power
  buffer_le : test.geometry.bufferPower ≤ 8
  error_eq : test.geometry.error = error
  angular : test.InAngularRoomsAt ⟨weight, W.maximumJoinEpsilon⟩
  thin : ∀ σ i x, x ∈ (test.geometry.room σ i).domain → |x.im| < width / 2
  controls : ∀ σ i l, (background l).reference = (fun t => (test.path.referenceBackground t l : ℂ)) ∧
    (background l).domain = {x | |x.im| < width / 2} ∧ (background l).constant ≤ bound ∧
    ∀ z, (background l).value z = (test.geometry.determination σ i).background z l

theorem RunsOver.mono {old Q : FreePath F} {M M' : ℝ} {J : ℕ} (h : RunsOver old M J Q) (le : M ≤ M') :
    RunsOver old M' J Q :=
  { h with
    value := fun t i => ⟨(h.value t i).1.trans le, (h.value t i).2.trans le⟩
    jets := fun t i r one low => (h.jets t i r one low).trans le }

/-- The free paths of a family have the path estimates of one order with every bounded holomorphic background on a
strip, for one common threshold and common constants. Source: `02-flags.tex:338–407,429–552,793–835`; `04-calculus.tex:46–57`. -/
def StripEstimates (A : ControlledPacketTests F b₁ R₁ ι) (N : ℕ) (width : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ (H : RateThreshold m) (clock constant : ℝ) (power : ℕ) (error : VanishingModulus)
    (exceptional : ℕ → VanishingModulus), CommonFar A H ∧ 0 < constant ∧
    ∀ a (Q : FreePath F) (D : BandDetermination Q) (start : ℝ), RunsOver (A.test a).path M (max N 2) Q →
      Q.uncappedAnchor = freeMarks (A.test a).path → Q.domain = univ → D.domain = interpolationStrip width →
      (∀ i, AnalyticOnNhd ℂ (fun z => D.background z i) D.domain) → (∀ z ∈ D.domain, ∀ i, ‖D.background z i‖ ≤ M) →
      (∀ (t : ℝ) i, D.background t i = (Q.referenceBackground t i : ℂ)) →
      (A.test a).workingAnchor - R₁.backstep ≤ start → clock ≤ start →
      (∀ u, start < u → H.Ready (A.test a).path u) →
      ∃ L : PathEstimates Q (fun _ _ => D) N 4 start,
        L.constant = constant ∧ L.polylogPower = power ∧ L.error = error ∧ L.exceptional_error = exceptional

/-- The finite jets of a tuned family pay the estimates up to their order.
Source: `02-flags.tex:338–407,429–552,793–835`; `04-calculus.tex:46–57`. -/
theorem StripEstimates.of_orders (anchors : PacketRegimeWitness C₀) (A : ControlledPacketTests F b₁ R₁ ι)
    (second : 2 ≤ R₁.jetOrder) (tuned : ∀ a, TunedFreeRules (A.test a).path) (N : ℕ)
    (orders : max N 2 ≤ R₁.jetOrder + R₁.taylorOrder) {width : ℝ} (positive : 0 < width) : StripEstimates A N width := by
  intro M hM
  have large : 0 < max M (stripJetBound M width) := hM.trans_le (le_max_left _ _)
  obtain ⟨H, clock, K, power, error, exceptional, common, kPositive, estimates⟩ :=
    controlledFamily_tunedPathEstimates anchors A second tuned large (half_pos positive) N orders
  refine ⟨H, clock, K, power, error, exceptional, common, kPositive, ?_⟩
  intro a Q D start over _ whole domain analytic bounded real late past ready
  exact estimates a Q D start ((over.mono (le_max_left _ _)).beyond start) whole late past ready
    (fun u _ => (trialBackground_of_strip hM.le positive domain analytic bounded real u).mono (le_max_right _ _))
    (fun i => by
      obtain ⟨c, defect⟩ := strip_defect domain positive analytic i
      exact ⟨c, fun x hx thin => defect x start hx thin⟩)

/-- One common threshold serves the prescribed backgrounds at every far real column of a tuned family. Where the threshold
is ready at the given lower end, past the cut of the member, the member starts there.
Source: `02-flags.tex:289–364,581–697,729–835`; `04-calculus.tex:46–77,675–687,795–812`. -/
theorem StripEstimates.prescribedMembers_atLower (anchors : PacketRegimeWitness C₀)
    (A : ControlledPacketTests F b₁ R₁ ι) (W : PacketRequest m n k b) {size width : ℝ}
    (supplied : StripEstimates A (W.jetOrder + W.taylorOrder) width)
    (shorter : R₁.backstep < W.backstep) (tuned : ∀ a, TunedFreeRules (A.test a).path)
    (large : 0 < size) (positive : 0 < width) :
    ∃ (H : RateThreshold m) (weight constant bound : ℝ) (power : ℕ) (error : VanishingModulus),
      CommonFar A H ∧ 0 < bound ∧ W.minimumSideWeight ≤ weight ∧
      ∀ a (time lower : ℝ) (g : ℂ → ComplexSpace m), H.Ready (A.test a).path time → lower < time →
        (A.test a).workingAnchor - R₁.backstep ≤ lower →
        AnalyticOnNhd ℂ g (interpolationStrip width) →
        (∀ z ∈ interpolationStrip width, ∀ l, ‖g z l‖ ≤ size) → (∀ (t : ℝ) l, (g t l).im = 0) →
        ∀ O : OrdinaryTest n b W.jetOrder, O.domain = interpolationStrip width →
          MapsTo O.value (interpolationStrip width) W.ordinary.larger → O.start ≤ lower →
          ∃ S : PrescribedMember W (A.test a).path O g lower time width weight constant bound power error,
            (A.test a).workingAnchor - R₁.backstep < lower → H.Ready (A.test a).path lower →
              S.test.geometry.commonStart = lower := by
  have half : 0 < width / 2 := half_pos positive
  let N := W.jetOrder + W.taylorOrder
  let J := N + 9
  obtain ⟨M, mPositive, mLarge, analytic⟩ := exists_prescribedPath (F := F) J positive large
  obtain ⟨Hpath, clock, Kpath, power, angular, exceptional, commonPath, kPositive, estimates⟩ := supplied M mPositive
  obtain ⟨weight, weightLarge, requested, dominance⟩ := nativeContour_sideWeight F W.minimumSideWeight
  obtain ⟨minimum, minPositive, minSmall, minJoin⟩ :=
    nativeContour_joinFloor W.maximumJoinEpsilon W.maximumJoinEpsilon_positive
  obtain ⟨floor, contour⟩ := preparedNativeContour_with_joins m kPositive.le weightLarge requested
    minPositive minSmall le_rfl (show (2 : ℝ) ≤ 4 by norm_num) power W.maximumJoinEpsilon W.maximumJoinEpsilon minJoin
    (fun _ => le_rfl) fun _ _ => rfl
  let big := max floor (16 / width + 1)
  obtain ⟨Hcontour, gap, commonContour, numerical⟩ :=
    controlledFamily_preparedContourThresholds anchors A mPositive kPositive.le power big
  obtain ⟨errorClock, errors⟩ := nativeContour_errors_after angular (exceptional 8) gap
  let bound := max M (loweredBound J M width)
  obtain ⟨Hlate, commonLate, late⟩ := controlledFamily_lateFloors A (Real.exp (max clock errorClock) + 1) one_pos
  obtain ⟨Hslack, commonSlack, slack⟩ := (commonPath.append commonContour).ready_with_left_slack
  refine ⟨⟨Hslack.comparisons ++ Hlate.comparisons⟩, weight, Kpath + 104, bound, power,
    nativeContourError angular (exceptional 8) gap, commonSlack.append commonLate,
    mPositive.trans_le (le_max_left _ _), requested, ?_⟩
  intro a time lower g ready before afterOld holomorphic bounded real O oDomain oRange afterO
  obtain ⟨readySlack, readyLate⟩ := (RateThreshold.ready_append Hslack Hlate).mp ready
  have past : (A.test a).workingAnchor - R₁.backstep < time := afterOld.trans_lt before
  have oldStarted : (A.test a).path.start < time := (A.test a).path_backstep.trans_lt past
  have clockBefore : max clock errorClock < time := by
    have h := ((late a time oldStarted readyLate).2.1 (A.test a).path.smallestNode).1
    rw [(A.test a).path.smallest_log time oldStarted] at h
    exact Real.exp_lt_exp.mp (by linarith)
  -- the start: the lower end where the thresholds are ready there, else just before the column
  obtain ⟨s₀, s, cutS, s₀s, sz, lowS, clockS₀, errorS₀, run, atLower⟩ : ∃ s₀ s : ℝ,
      (A.test a).workingAnchor - R₁.backstep < s₀ ∧ s₀ < s ∧ s < time ∧ lower ≤ s ∧ clock < s₀ ∧
        errorClock < s₀ ∧ (∀ u, s₀ ≤ u →
          (⟨Hpath.comparisons ++ Hcontour.comparisons⟩ : RateThreshold m).Ready (A.test a).path u) ∧
        ((A.test a).workingAnchor - R₁.backstep < lower →
          (⟨Hslack.comparisons ++ Hlate.comparisons⟩ : RateThreshold m).Ready (A.test a).path lower → s = lower) := by
    by_cases early : (A.test a).workingAnchor - R₁.backstep < lower ∧
      (⟨Hslack.comparisons ++ Hlate.comparisons⟩ : RateThreshold m).Ready (A.test a).path lower
    · obtain ⟨cutL, readyL⟩ := early
      obtain ⟨slackL, lateL⟩ := (RateThreshold.ready_append Hslack Hlate).mp readyL
      have startedL : (A.test a).path.start < lower := (A.test a).path_backstep.trans_lt cutL
      have clockL : max clock errorClock < lower := by
        have h := ((late a lower startedL lateL).2.1 (A.test a).path.smallestNode).1
        rw [(A.test a).path.smallest_log lower startedL] at h
        exact Real.exp_lt_exp.mp (by linarith)
      obtain ⟨s₀, cutS, lowS, sBefore, run⟩ := slack a (max clock errorClock) lower cutL clockL slackL
      exact ⟨s₀, lower, cutS, sBefore, before, le_rfl, (le_max_left _ _).trans_lt lowS,
        (le_max_right _ _).trans_lt lowS, run, fun _ _ => rfl⟩
    · obtain ⟨s₀, cutS, lowS, sBefore, run⟩ := slack a (max lower (max clock errorClock)) time past
        (max_lt before clockBefore) readySlack
      refine ⟨s₀, (s₀ + time) / 2, cutS, by linarith, by linarith, ?_,
        ((le_max_left _ _).trans (le_max_right _ _)).trans_lt lowS,
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt lowS, run, fun cutL readyL => (early ⟨cutL, readyL⟩).elim⟩
      have : lower < s₀ := (le_max_left _ _).trans_lt lowS
      linarith
  have tunedMarked := FreePath.freeMarked_tuned (tuned a)
  obtain ⟨P, D, native, whole, freeEq, startEq, anchorEq, markEq, rules, freeReal, dDomain, bg, reference, bounds,
    realBound⟩ := analytic (FreePath.freeMarked (A.test a).path) tunedMarked.follows g holomorphic bounded real
  have over : RunsOver (A.test a).path M (max N 2) P := runsOver_of_native positive freeEq startEq anchorEq markEq
    freeReal native (by omega) (fun l => ⟨(bounds l).1, (bounds l).2.2.1, (bounds l).2.2.2⟩) realBound
  have backgroundAnalytic (i : Fin m) : AnalyticOnNhd ℂ (fun z => D.background z i) D.domain := by
    intro x hx
    rw [bg]
    exact analyticAt_pi_iff.mp (holomorphic x (dDomain ▸ hx)) i
  have backgroundBound (x : ℂ) (hx : x ∈ D.domain) (i : Fin m) : ‖D.background x i‖ ≤ size := by
    rw [bg]
    exact bounded x (dDomain ▸ hx) i
  have realBg (t : ℝ) (l : Fin m) : D.background t l = (P.referenceBackground t l : ℂ) := by
    rw [bg, reference]
  have startP : P.start = (A.test a).path.start := startEq
  have freeP : P.freeLog = (A.test a).path.freeLog := freeEq
  have anchorP : P.anchor = (A.test a).path.anchor := anchorEq
  have first : P.start ≤ s₀ := by rw [startP]; exact (A.test a).path_backstep.trans cutS.le
  have both (u : ℝ) (pastU : s₀ < u) := (RateThreshold.ready_append Hpath Hcontour).mp (run u pastU.le)
  obtain ⟨L, const, poly, ang, exc⟩ := estimates a P D s₀ over markEq whole dDomain backgroundAnalytic
    (fun z hz i => (backgroundBound z hz i).trans mLarge) realBg cutS.le clockS₀.le (fun u pastU => (both u pastU).1)
  have boundRe (u : ℝ) (i : Fin m) :
      |P.referenceBackground u i| ≤ M ∧ |deriv (fun t => P.referenceBackground t i) u| ≤ M := over.value u i
  have pay (u : ℝ) (pastU : s₀ < u) :=
    numerical a P u (cutS.trans pastU) (both u pastU).2 (first.trans_lt pastU) freeP (boundRe u)
  have errorBound (u : ℝ) (pastU : s₀ < u) := errors u (errorS₀.trans pastU)
  have floorLe : floor ≤ big := le_max_left _ _
  obtain ⟨V, start, weightEq, constantEq, errorEq, epsilonEq, orderEq, powerEq, bufferEq, _⟩ :=
    contour L const.le poly.le s₀ s le_rfl s₀s (first.trans s₀s.le)
      (fun r j positive _ => dominance r j positive)
      (fun u pastU => ang.symm ▸ (errorBound u pastU).1)
      (fun u pastU i => floorLe.trans ((pay u pastU).1 i).1)
      (fun u pastU i j ordered => floorLe.trans ((pay u pastU).2 i j ordered).1)
      (fun u pastU i => ((pay u (s₀s.trans pastU)).1 i).2) gap
      (fun u pastU i j ordered => ((pay u pastU).2 i j ordered).2)
      (fun u pastU => by rw [ang, exc]; exact (errorBound u (s₀s.trans pastU)).2)
  have wide (i : Fin m) (u : ℝ) (pastU : s₀ < u) : 8 / width ≤ P.rate i u := by
    have level := ((pay u pastU).1 i).1
    have rate := (L.first_bounds i u pastU).1
    have budget : 16 / width + 1 ≤ big := le_max_right _ _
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
  obtain ⟨G, startG, det, weightG, powerG, epsG, constantG, errorG, jetG, polyG, bufferG, shrinks, sideWidth, lowest⟩ :=
    AngularGeometry.exists_chartCut V.geometry
  have startS : G.commonStart = s := startG.trans start
  have background (σ : Bool) (i : Fin m) : (G.determination σ i).background = D.background := by
    rw [det, V.determination σ i]
  let T : PacketTest F n b W := {
    path := P
    ordinary := O
    workingAnchor := s + W.backstep
    working_anchor_after_tuning := by
      rw [anchorP]
      have := (A.test a).working_anchor_after_tuning
      linarith
    geometry := G
    geometry_order := by rw [jetG, orderEq]
    side_weight_guard := weightG.symm ▸ V.side_weight
    join_epsilon_guard := fun j => by rw [epsG]; exact V.epsilon_bound j
    full_ordinary_range := fun σ j x hx _ => by
      have thin := narrow σ j x ((shrinks σ j).2 hx)
      have inside : x ∈ interpolationStrip width := by
        change |x.im| < width
        linarith
      exact ⟨oDomain ▸ inside, oRange inside⟩
    backstep_room := by rw [add_sub_cancel_right]; exact afterO.trans lowS
    path_backstep := by rw [add_sub_cancel_right]; exact first.trans s₀s.le
    geometry_backstep := by rw [add_sub_cancel_right]; exact startS }
  have lowerable (l : Fin m) := ControlledBackground.lower (native l) (show W.taylorOrder ≤ J by omega) positive
    (bounds l).2.2.2
  choose lowered loweredDomain loweredValue loweredReference loweredSmall using lowerable
  refine ⟨{
    test := T
    background := lowered
    ordinary := rfl
    free_log := freeP
    anchor := anchorP
    path_start := startP
    marks := markEq
    tuned := over.tuned (tuned a)
    real := freeReal
    started := by change lower ≤ G.commonStart; rw [startS]; exact lowS
    before := by change G.commonStart < time; rw [startS]; exact sz
    usable := ?_
    prescribed := reference
    bounded := fun t l => ⟨(realBound t l).1.trans (le_max_left _ _), (realBound t l).2.trans (le_max_left _ _)⟩
    side_power := powerG.trans V.side_power
    constant_le := (constantG.trans constantEq).le
    power_le := (polyG.trans powerEq).le
    buffer_le := by change G.bufferPower ≤ 8; rw [bufferG, bufferEq]; decide
    error_eq := by change G.error = _; rw [errorG, errorEq, ang, exc]
    angular := ?_
    thin := fun σ i x hx => narrow σ i x ((shrinks σ i).2 hx)
    controls := fun σ i l => ⟨(loweredReference l).trans (bounds l).2.2.1, ?_,
      (loweredSmall l).trans (le_max_right _ _), fun z => ?_⟩ }, fun cutL readyL => ?_⟩
  · intro σ j zero
    have late : (G.room σ j).start < time := by rw [G.common_start σ j, startS]; exact sz
    refine ⟨G.root_ray j zero σ time late, ?_⟩
    have collar := (G.room σ j).collar_small time late
    have order := (G.room σ j).ordered time late
    have side := (G.room σ j).side_positive time late
    have width := (G.room σ j).collar_positive time late
    change signedHeight σ (time : ℂ) ≤ (G.room σ j).side (time : ℂ).re
    rw [Complex.ofReal_re]
    have level : signedHeight σ (time : ℂ) = 0 := by simp [signedHeight]
    rw [level]
    linarith only [collar.1, order.2.1, side, width]
  · refine ⟨fun j => congrFun (epsG.trans epsilonEq) j, weightG.trans weightEq, ?_, ?_, ?_⟩
    · intro σ j u pastU
      exact sideWidth σ j u ((G.common_start σ j).ge.trans_lt pastU)
    · change G.sidePower + 2 ≤ G.bufferPower
      rw [powerG, V.side_power, bufferG, bufferEq]
      norm_num
    · intro σ j zero u pastU
      exact lowest σ j zero u ((G.common_start σ j).ge.trans_lt pastU)
  · rw [loweredDomain, (bounds l).1, inter_self]
  · rw [loweredValue, (bounds l).2.1]
    exact (congrFun (congrFun (background σ i) z) l).symm
  · exact startS.trans (atLower cutL readyL)

/-- One common threshold serves the prescribed backgrounds at every far real column of a tuned family. Source:
`02-flags.tex:289–364,581–697,729–835`; `04-calculus.tex:46–77,675–687,795–812`. -/
theorem StripEstimates.prescribedMembers (anchors : PacketRegimeWitness C₀)
    (A : ControlledPacketTests F b₁ R₁ ι) (W : PacketRequest m n k b) {size width : ℝ}
    (supplied : StripEstimates A (W.jetOrder + W.taylorOrder) width)
    (shorter : R₁.backstep < W.backstep) (tuned : ∀ a, TunedFreeRules (A.test a).path)
    (large : 0 < size) (positive : 0 < width) :
    ∃ (H : RateThreshold m) (weight constant bound : ℝ) (power : ℕ) (error : VanishingModulus),
      CommonFar A H ∧ 0 < bound ∧ W.minimumSideWeight ≤ weight ∧
      ∀ a (time lower : ℝ) (g : ℂ → ComplexSpace m), H.Ready (A.test a).path time → lower < time →
        (A.test a).workingAnchor - R₁.backstep ≤ lower →
        AnalyticOnNhd ℂ g (interpolationStrip width) →
        (∀ z ∈ interpolationStrip width, ∀ l, ‖g z l‖ ≤ size) → (∀ (t : ℝ) l, (g t l).im = 0) →
        ∀ O : OrdinaryTest n b W.jetOrder, O.domain = interpolationStrip width →
          MapsTo O.value (interpolationStrip width) W.ordinary.larger → O.start ≤ lower →
          Nonempty (PrescribedMember W (A.test a).path O g lower time width weight constant bound power error) := by
  obtain ⟨H, weight, constant, bound, power, error, common, positiveBound, requested, serve⟩ :=
    StripEstimates.prescribedMembers_atLower anchors A W supplied shorter tuned large positive
  exact ⟨H, weight, constant, bound, power, error, common, positiveBound, requested,
    fun a time lower g ready before after analytic bounded real O oDomain oRange afterO =>
      (serve a time lower g ready before after analytic bounded real O oDomain oRange afterO).nonempty⟩

/-- One common threshold serves the prescribed backgrounds at every far real column of a tuned family whose jets reach the
orders of the request. Source: `02-flags.tex:289–364,581–697,729–835`; `04-calculus.tex:46–77,675–687,795–812`. -/
theorem controlledFamily_prescribedMembers (anchors : PacketRegimeWitness C₀)
    (A : ControlledPacketTests F b₁ R₁ ι) (W : PacketRequest m n k b)
    (second : 2 ≤ R₁.jetOrder) (orders : W.jetOrder + W.taylorOrder + 2 ≤ R₁.jetOrder + R₁.taylorOrder)
    (shorter : R₁.backstep < W.backstep) (tuned : ∀ a, TunedFreeRules (A.test a).path)
    {size width : ℝ} (large : 0 < size) (positive : 0 < width) :
    ∃ (H : RateThreshold m) (weight constant bound : ℝ) (power : ℕ) (error : VanishingModulus),
      CommonFar A H ∧ 0 < bound ∧ W.minimumSideWeight ≤ weight ∧
      ∀ a (time lower : ℝ) (g : ℂ → ComplexSpace m), H.Ready (A.test a).path time → lower < time →
        (A.test a).workingAnchor - R₁.backstep ≤ lower →
        AnalyticOnNhd ℂ g (interpolationStrip width) →
        (∀ z ∈ interpolationStrip width, ∀ l, ‖g z l‖ ≤ size) → (∀ (t : ℝ) l, (g t l).im = 0) →
        ∀ O : OrdinaryTest n b W.jetOrder, O.domain = interpolationStrip width →
          MapsTo O.value (interpolationStrip width) W.ordinary.larger → O.start ≤ lower →
          Nonempty (PrescribedMember W (A.test a).path O g lower time width weight constant bound power error) :=
  StripEstimates.prescribedMembers anchors A W
    (StripEstimates.of_orders anchors A second tuned (W.jetOrder + W.taylorOrder) (by omega) positive) shorter tuned
    large positive

#print axioms StripEstimates.prescribedMembers_atLower
#print axioms StripEstimates.prescribedMembers
#print axioms controlledFamily_prescribedMembers

/-- The members with prescribed backgrounds at any far real columns form one controlled family in
angular rooms. A member starts at its lower end where that end lies past the cut and the threshold is ready there. Its
rates and gaps after its start exceed every level which those of the given family pay.
Source: `02-flags.tex:289–364,581–697,729–835`; `04-calculus.tex:46–77,675–687,795–812`. -/
theorem StripEstimates.prescribedFamily_atLower (anchors : PacketRegimeWitness C₀)
    (A : ControlledPacketTests F b₁ R₁ ι) (W : PacketRequest m n k b) {size width : ℝ}
    (supplied : StripEstimates A (W.jetOrder + W.taylorOrder) width)
    (shorter : R₁.backstep < W.backstep) (tuned : ∀ a, TunedFreeRules (A.test a).path)
    (large : 0 < size) (positive : 0 < width) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ (κ : Type) (member : κ → ι) (time lower : κ → ℝ)
      (g : κ → ℂ → ComplexSpace m) (O : StripTests n b κ), O.width = width →
        (∀ a, MapsTo (O.value a) (interpolationStrip width) W.ordinary.larger) → (∀ a, O.start a ≤ lower a) →
        O.SlowAbout (fun a => (A.test (member a)).path.anchor) lower →
        (∀ a, H.Ready (A.test (member a)).path (time a)) → (∀ a, lower a < time a) →
        (∀ a, (A.test (member a)).workingAnchor - R₁.backstep ≤ lower a) →
        (∀ a, AnalyticOnNhd ℂ (g a) (interpolationStrip width)) →
        (∀ a, ∀ z ∈ interpolationStrip width, ∀ l, ‖g a z l‖ ≤ size) →
        (∀ a (t : ℝ) l, (g a t l).im = 0) →
        ∃ B : ControlledPacketTests F b W κ, B.InAngularRooms ∧
          Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧
          (∀ a, (B.test a).ordinary = O.test W.jetOrder a ∧
            (B.test a).path.freeLog = (A.test (member a)).path.freeLog ∧
            (B.test a).path.anchor = (A.test (member a)).path.anchor ∧
            TunedFreeRules (B.test a).path ∧ (B.test a).geometry.sidePower = 2 ∧
            lower a ≤ (B.test a).geometry.commonStart ∧ (B.test a).geometry.commonStart < time a ∧
            (∀ σ (j : Fin m), j.val = 0 → (time a : ℂ) ∈ usablePacketBand (B.test a) σ j) ∧
            ∀ (t : ℝ) l, ((B.test a).path.referenceBackground t l : ℂ) = g a t l) ∧
          (∀ a, (B.test a).path.start = (A.test (member a)).path.start ∧
            (B.test a).path.uncappedAnchor = freeMarks (A.test (member a)).path ∧
            ∀ l, (B.test a).path.referenceLog (F.freeNode l) = (A.test (member a)).path.referenceLog (F.freeNode l)) ∧
          (∀ a, (A.test (member a)).workingAnchor - R₁.backstep < lower a →
            H.Ready (A.test (member a)).path (lower a) → (B.test a).geometry.commonStart = lower a) ∧
          ∀ far : RateThreshold m, CommonFar B far → ∃ far' : RateThreshold m, CommonFar A far' ∧
            ∀ a u, (B.test a).geometry.commonStart < u → far'.Ready (A.test (member a)).path u →
              far.Ready (B.test a).path u := by
  classical
  obtain ⟨H, weight, constant, bound, power, error, common, boundPositive, requested, serve⟩ :=
    supplied.prescribedMembers_atLower anchors A W shorter tuned large positive
  refine ⟨H, common, fun κ member time lower g O same range started slow ready before after analytic bounded real => ?_⟩
  subst same
  have members (a : κ) :=
    (serve (member a) (time a) (lower a) (g a) (ready a) (before a) (after a) (analytic a) (bounded a) (real a)
      (O.test W.jetOrder a) (O.test_domain _ a) (by rw [O.test_value]; exact range a)
      ((O.test_start _ a).le.trans (started a)))
  let S := fun a => Classical.choose (members a)
  let T := fun a => (S a).test
  have cut (a : κ) : lower a ≤ (T a).workingAnchor - W.backstep :=
    (S a).started.trans (T a).geometry_backstep.le
  have anchorAt : (fun a => (A.test (member a)).path.anchor) = fun a => (T a).path.anchor :=
    funext fun a => (S a).anchor.symm
  obtain ⟨B, tests, _, taylor⟩ := exists_stripFamily (R := W) O T (fun a => (S a).ordinary)
    (by
      have later := slow.later cut
      rwa [anchorAt] at later)
    (fun a => (S a).thin) (rateGapThreshold A) (fun _ h => (rateGapThreshold_shape A h).1)
    (fun _ h => rateGapThreshold_complete A h)
    (fun a => by
      change -A.anchorFloor ≤ (S a).test.path.anchor
      rw [(S a).anchor]
      exact A.anchor_floor (member a))
    (fun a => (S a).tuned.follows)
    (capControl_of_free A.cap_control T member (fun a => (S a).real) fun a => (after a).trans (cut a))
    boundPositive error
    (fun a => ⟨(S a).constant_le, (S a).power_le, (S a).buffer_le, fun u _ => by
      change (S a).test.geometry.error.value u ≤ _
      rw [(S a).error_eq]⟩)
    (fun a _ _ => (S a).background)
    (fun a σ j l => ⟨((S a).controls σ j l).2.2.1, fun u => congrFun ((S a).controls σ j l).1 u, fun z hz =>
      ⟨by rw [((S a).controls σ j l).2.1]; exact (S a).thin σ j z hz, ((S a).controls σ j l).2.2.2 z⟩⟩)
  have testAt (a : κ) : B.test a = T a := congrFun tests a
  refine ⟨B, ⟨_, requested, fun a => by rw [testAt]; exact (S a).angular⟩, taylor, fun a => ?_, fun a => ?_,
    fun a cutL readyL => by rw [testAt]; exact Classical.choose_spec (members a) cutL readyL, fun far shape => ?_⟩
  · rw [testAt]
    exact ⟨(S a).ordinary, (S a).free_log, (S a).anchor, (S a).tuned, (S a).side_power, (S a).started, (S a).before,
      (S a).usable, (S a).prescribed⟩
  · rw [testAt]
    exact ⟨(S a).path_start, (S a).marks, (S a).real⟩
  -- the levels of the new family are paid by the given one
  let level : ℝ := 1 + (far.comparisons.map fun e => |e.2|).sum
  have levels (e : RateExpression m × ℝ) (mem : e ∈ far.comparisons) : e.2 ≤ level := by
    have h := List.single_le_sum (l := far.comparisons.map fun e => |e.2|)
      (by rintro _ h; obtain ⟨e, _, rfl⟩ := List.mem_map.mp h; exact abs_nonneg _) |e.2| (List.mem_map_of_mem mem)
    have := le_abs_self e.2
    dsimp only [level]
    linarith
  have levelPositive : 0 < level := by
    have : 0 ≤ (far.comparisons.map fun e => |e.2|).sum := List.sum_nonneg (by
      rintro _ h; obtain ⟨e, _, rfl⟩ := List.mem_map.mp h; exact abs_nonneg _)
    dsimp only [level]
    linarith
  obtain ⟨far', common', floors⟩ := controlledFamily_preparedAllFloors anchors A boundPositive levelPositive
  refine ⟨far', common', fun a u lateU readyA e mem => ?_⟩
  rw [testAt] at lateU
  have past : (A.test (member a)).workingAnchor - R₁.backstep < u :=
    ((after a).trans (S a).started).trans_lt lateU
  have oldPast : (A.test (member a)).path.start < u := (A.test (member a)).path_backstep.trans_lt past
  have newPast : (T a).path.start < u := ((T a).geometry.path_start).trans_lt lateU
  obtain ⟨nodes, gaps⟩ := floors (member a) u past readyA (T a).path.referenceBackground
    (T a).path.referenceBackground_smooth ((S a).bounded u)
  let P := FreePath.withReferenceBackground (A.test (member a)).path (T a).path.referenceBackground
    (T a).path.referenceBackground_smooth
  have same (i : Fin m) := FreePath.native_log_rate_eq P (T a).path (S a).free_log.symm rfl oldPast newPast i
  refine (levels e mem).trans ?_
  rw [testAt]
  rcases shape e mem with ⟨j, eq⟩ | ⟨j, eq⟩ | ⟨i, j, ordered, eq⟩ | ⟨i, j, ordered, eq⟩ <;> rw [eq]
  · change level ≤ (T a).path.referenceLog j u
    rw [← (same j).1]
    exact (nodes j).1
  · change level ≤ (T a).path.rate j u
    rw [← (same j).2]
    exact (nodes j).2
  · simp only [RateExpression.eval, neg_one_mul, ← sub_eq_add_neg]
    rw [← (same i).1, ← (same j).1]
    exact (gaps i j ordered).1
  · simp only [RateExpression.eval, neg_one_mul, ← sub_eq_add_neg]
    rw [← (same i).2, ← (same j).2]
    exact (gaps i j ordered).2

/-- The members with prescribed backgrounds at any far real columns form one controlled family in angular rooms, whose
rates and gaps at these columns exceed every level which those of the given family pay.
Source: `02-flags.tex:289–364,581–697,729–835`; `04-calculus.tex:46–77,675–687,795–812`. -/
theorem StripEstimates.prescribedFamily (anchors : PacketRegimeWitness C₀)
    (A : ControlledPacketTests F b₁ R₁ ι) (W : PacketRequest m n k b) {size width : ℝ}
    (supplied : StripEstimates A (W.jetOrder + W.taylorOrder) width)
    (shorter : R₁.backstep < W.backstep) (tuned : ∀ a, TunedFreeRules (A.test a).path)
    (large : 0 < size) (positive : 0 < width) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ (κ : Type) (member : κ → ι) (time lower : κ → ℝ)
      (g : κ → ℂ → ComplexSpace m) (O : StripTests n b κ), O.width = width →
        (∀ a, MapsTo (O.value a) (interpolationStrip width) W.ordinary.larger) → (∀ a, O.start a ≤ lower a) →
        O.SlowAbout (fun a => (A.test (member a)).path.anchor) lower →
        (∀ a, H.Ready (A.test (member a)).path (time a)) → (∀ a, lower a < time a) →
        (∀ a, (A.test (member a)).workingAnchor - R₁.backstep ≤ lower a) →
        (∀ a, AnalyticOnNhd ℂ (g a) (interpolationStrip width)) →
        (∀ a, ∀ z ∈ interpolationStrip width, ∀ l, ‖g a z l‖ ≤ size) →
        (∀ a (t : ℝ) l, (g a t l).im = 0) →
        ∃ B : ControlledPacketTests F b W κ, B.InAngularRooms ∧
          Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧
          (∀ a, (B.test a).ordinary = O.test W.jetOrder a ∧
            (B.test a).path.freeLog = (A.test (member a)).path.freeLog ∧
            (B.test a).path.anchor = (A.test (member a)).path.anchor ∧
            TunedFreeRules (B.test a).path ∧ (B.test a).geometry.sidePower = 2 ∧
            lower a ≤ (B.test a).geometry.commonStart ∧ (B.test a).geometry.commonStart < time a ∧
            (∀ σ (j : Fin m), j.val = 0 → (time a : ℂ) ∈ usablePacketBand (B.test a) σ j) ∧
            ∀ (t : ℝ) l, ((B.test a).path.referenceBackground t l : ℂ) = g a t l) ∧
          (∀ a, (B.test a).path.start = (A.test (member a)).path.start ∧
            (B.test a).path.uncappedAnchor = freeMarks (A.test (member a)).path ∧
            ∀ l, (B.test a).path.referenceLog (F.freeNode l) = (A.test (member a)).path.referenceLog (F.freeNode l)) ∧
          ∀ far : RateThreshold m, CommonFar B far → ∃ far' : RateThreshold m, CommonFar A far' ∧
            ∀ a, far'.Ready (A.test (member a)).path (time a) → far.Ready (B.test a).path (time a) := by
  obtain ⟨H, common, member⟩ := supplied.prescribedFamily_atLower anchors A W shorter tuned large positive
  refine ⟨H, common, fun κ index time lower g O same range started slow ready before after analytic bounded real => ?_⟩
  obtain ⟨B, rooms, taylor, data, same', -, floors⟩ :=
    member κ index time lower g O same range started slow ready before after analytic bounded real
  refine ⟨B, rooms, taylor, data, same', fun far common' => ?_⟩
  obtain ⟨far', commonFar', pays⟩ := floors far common'
  exact ⟨far', commonFar', fun a readyA => pays a (time a) (data a).2.2.2.2.2.2.1 readyA⟩

/-- The members with prescribed backgrounds, when the jets of the given family reach the orders of the request.
Source: `02-flags.tex:289–364,581–697,729–835`; `04-calculus.tex:46–77,675–687,795–812`. -/
theorem controlledFamily_prescribedFamily (anchors : PacketRegimeWitness C₀)
    (A : ControlledPacketTests F b₁ R₁ ι) (W : PacketRequest m n k b)
    (second : 2 ≤ R₁.jetOrder) (orders : W.jetOrder + W.taylorOrder + 2 ≤ R₁.jetOrder + R₁.taylorOrder)
    (shorter : R₁.backstep < W.backstep) (tuned : ∀ a, TunedFreeRules (A.test a).path)
    {size width : ℝ} (large : 0 < size) (positive : 0 < width) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ (κ : Type) (member : κ → ι) (time lower : κ → ℝ)
      (g : κ → ℂ → ComplexSpace m) (O : StripTests n b κ), O.width = width →
        (∀ a, MapsTo (O.value a) (interpolationStrip width) W.ordinary.larger) → (∀ a, O.start a ≤ lower a) →
        O.SlowAbout (fun a => (A.test (member a)).path.anchor) lower →
        (∀ a, H.Ready (A.test (member a)).path (time a)) → (∀ a, lower a < time a) →
        (∀ a, (A.test (member a)).workingAnchor - R₁.backstep ≤ lower a) →
        (∀ a, AnalyticOnNhd ℂ (g a) (interpolationStrip width)) →
        (∀ a, ∀ z ∈ interpolationStrip width, ∀ l, ‖g a z l‖ ≤ size) →
        (∀ a (t : ℝ) l, (g a t l).im = 0) →
        ∃ B : ControlledPacketTests F b W κ, B.InAngularRooms ∧
          Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧
          (∀ a, (B.test a).ordinary = O.test W.jetOrder a ∧
            (B.test a).path.freeLog = (A.test (member a)).path.freeLog ∧
            (B.test a).path.anchor = (A.test (member a)).path.anchor ∧
            TunedFreeRules (B.test a).path ∧ (B.test a).geometry.sidePower = 2 ∧
            lower a ≤ (B.test a).geometry.commonStart ∧ (B.test a).geometry.commonStart < time a ∧
            (∀ σ (j : Fin m), j.val = 0 → (time a : ℂ) ∈ usablePacketBand (B.test a) σ j) ∧
            ∀ (t : ℝ) l, ((B.test a).path.referenceBackground t l : ℂ) = g a t l) ∧
          ∀ far : RateThreshold m, CommonFar B far → ∃ far' : RateThreshold m, CommonFar A far' ∧
            ∀ a, far'.Ready (A.test (member a)).path (time a) → far.Ready (B.test a).path (time a) := by
  obtain ⟨H, common, member⟩ := StripEstimates.prescribedFamily anchors A W
    (StripEstimates.of_orders anchors A second tuned (W.jetOrder + W.taylorOrder) (by omega) positive) shorter tuned
    large positive
  refine ⟨H, common, fun κ index time lower g O same range started slow ready before after analytic bounded real => ?_⟩
  obtain ⟨B, rooms, taylor, data, _, levels⟩ :=
    member κ index time lower g O same range started slow ready before after analytic bounded real
  exact ⟨B, rooms, taylor, data, levels⟩

#print axioms StripEstimates.prescribedFamily_atLower
#print axioms StripEstimates.prescribedFamily
#print axioms controlledFamily_prescribedFamily

end Hilbert16.CleanRoom
