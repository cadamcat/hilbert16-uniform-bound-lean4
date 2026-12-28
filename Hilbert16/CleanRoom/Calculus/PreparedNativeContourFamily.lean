import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedNativeAnalyticStrip
import Hilbert16.CleanRoom.Calculus.PreparedNativeBackgroundDisk
import Hilbert16.CleanRoom.Calculus.PreparedNativeChartTest
import Hilbert16.CleanRoom.Calculus.PreparedNativeContour
import Hilbert16.CleanRoom.Calculus.PreparedNativeContourThresholds
import Hilbert16.CleanRoom.Calculus.PreparedNativeFamilyEstimates
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.FrameSeed
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
/-! # A common native chart contour for selected interpolants -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open scoped ContDiff Topology

variable {Tag : Type} {m n n₀ n₁ k : ℕ} {F : FlagSignature m k}
  {b : Space n} {b₀ : Space n₀} {b₁ : Space n₁}
  {C : RealFlagCoordinates F n b} {C₀ : PacketCore Tag F n₀ b₀}
  {R : PacketRequest m n k b} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}

/-- The selected native chart and the compact interpolation reserve
fix the common contour estimates before any member, ordinary function,
or start is chosen. Only the original numerical comparisons
are read, at columns strictly beyond their tested cut.
Source: `02-flags.tex:289–364,581–697,793–835`;
`04-calculus.tex:46–77,751–812,839–855`. -/
theorem controlledFamily_selectedNativeContours (anchors : PacketRegimeWitness C₀)
    (A : ControlledPacketTests F b₁ R₁ ι) (E : FlagChartExtension C)
    (core : PacketCore (FlagLift F) F n b) (supplies : RootFrame.Supplies core E)
    {width sidePower : ℝ} (widthPositive : 0 < width) (lowerSide : 2 ≤ sidePower)
    (upperSide : sidePower ≤ 4) {K : Set (ComplexSpace n)} (compact : IsCompact K)
    (fit : K ⊆ E.domain ∩ R.ordinary.larger) :
    ∃ (H : RateThreshold m) (clock constant sideWeight : ℝ) (power : ℕ)
      (error : VanishingModulus) (bound : ℝ),
      CommonFar A H ∧ 0 < bound ∧ R.minimumSideWeight ≤ sideWeight ∧
      ∀ a (O : OrdinaryTest n b R.jetOrder),
        O.domain = interpolationStrip width → MapsTo O.value (interpolationStrip width) K →
        (∀ u, O.real_reference u ∈ ball b E.radius) →
        ∀ {S : FlagSequence F} {B : ℝ} (X : ExplicitFlagPaths S B) (q : ℕ),
          (A.test a).path.freeLog = (X.path q).freeLog → (A.test a).path.anchor = (X.path q).anchor →
          (A.test a).path.uncappedAnchor = (X.path q).uncappedAnchor →
          (∀ l, GlobalFreeNodeRule S (X.subsequence q) (X.path q) B (X.tuning q) l) →
          (∀ l, X.tuning q l ≤ 1) → (A.test a).path.start < (A.test a).path.anchor - B →
          ∀ s₀ s : ℝ, clock ≤ s₀ → (A.test a).workingAnchor - R₁.backstep ≤ s₀ →
            (A.test a).path.anchor - B ≤ s₀ → s₀ < s →
            (A.test a).path.anchor ≤ s + R.backstep → O.start ≤ s →
            (∀ u, s₀ < u → H.Ready (A.test a).path u) →
            ∃ (T : PacketTest F n b R) (evaluation : PacketFlagEvaluation core T)
              (background : Fin m → ControlledBackground R.taylorOrder),
              T.ordinary = O ∧ T.path.freeLog = (A.test a).path.freeLog ∧
              T.path.start = (A.test a).path.start ∧ T.path.anchor = (A.test a).path.anchor ∧
              T.path.uncappedAnchor = (A.test a).path.uncappedAnchor ∧ FollowsFreeRules T.path ∧
              (∀ l, T.path.referenceLog (F.freeNode l) = (A.test a).path.referenceLog (F.freeNode l)) ∧
              T.workingAnchor = s + R.backstep ∧ T.geometry.commonStart = s ∧
              T.geometry.constant = constant ∧ T.geometry.sideWeight = sideWeight ∧
              T.geometry.sidePower = sidePower ∧ T.geometry.polylogPower = power ∧
              T.geometry.error = error ∧ T.geometry.bufferPower = 8 ∧
              T.geometry.epsilon = (fun j => min (R.maximumJoinEpsilon j) (1 / 2)) ∧ ChartTestRooms E T ∧
              (∀ sign j z, z ∈ (T.geometry.room sign j).domain →
                |z.im| < width / 2 ∧ T.ordinary.value z ∈ E.domain ∧ ChartLogRegion T.path j z) ∧
              (∀ l, (background l).reference = (fun t => (T.path.referenceBackground t l : ℂ)) ∧
                (background l).domain = {z | |z.im| < width / 2} ∧ (background l).constant ≤ bound ∧
                (background l).value = fun z => E.background (T.ordinary.value z) l) ∧
              evaluation.lift = (fun _ j => flagBandLift T.path j) ∧
              (∀ x ∈ core.realDomain, evaluation.lift true core.firstBand = core.realLift x) ∧
              ∀ c, evaluation.cutoffDomain c = Seed.domain (core.cutoff c) T.input none := by
  have chartFit : K ⊆ E.domain := fit.trans inter_subset_left
  obtain ⟨Mr, mrPositive, analytic⟩ := FlagChartExtension.nativeAnalyticStrip E R.taylorOrder widthPositive compact chartFit
  obtain ⟨Mc, _, complexBound⟩ := FlagChartExtension.background_bound_on_compact E compact chartFit
  let M := max Mr Mc
  have mPositive : 0 < M := mrPositive.trans_le (le_max_left _ _)
  obtain ⟨Hpath, clock, Kpath, power, angular, exceptional, commonPath, kPositive, estimates⟩ :=
    controlledFamily_preparedNativePathEstimates anchors A mPositive widthPositive (R.jetOrder + R.taylorOrder)
  obtain ⟨weight, weightLarge, requested, dominance⟩ := nativeContour_sideWeight F R.minimumSideWeight
  obtain ⟨minimum, minPositive, minSmall, minCeiling⟩ :=
    nativeContour_ceilingFloor R.maximumJoinEpsilon R.maximumJoinEpsilon_positive
  obtain ⟨floor, contour⟩ := preparedNativeContour_at_start m kPositive.le weightLarge requested
    minPositive minSmall lowerSide upperSide power R.maximumJoinEpsilon minCeiling
  let large := max floor (16 / width + 1)
  obtain ⟨Hcontour, gap, commonContour, numerical⟩ :=
    controlledFamily_preparedContourThresholds anchors A mPositive kPositive.le power large
  obtain ⟨errorClock, errors⟩ := nativeContour_errors_after angular (exceptional 8) gap
  let H : RateThreshold m := ⟨Hpath.comparisons ++ Hcontour.comparisons⟩
  refine ⟨H, max clock errorClock, Kpath + 104, weight, power, nativeContourError angular (exceptional 8) gap, M,
    commonPath.append commonContour, mPositive, requested, ?_⟩
  intro a O ordinaryDomain ordinaryRange realFit S B X q free mark uncapped global small paidBack
    s₀ s afterClock afterOld afterPaid cut afterTune afterOrdinary ready
  let old := A.test a
  obtain ⟨P, D, controls, whole, freeEq, startEq, anchorEq, markEq, rules, freeReal, dDomain, bg, _, bounds, realBound⟩ :=
    analytic O ordinaryDomain ordinaryRange realFit old.path (A.free_rules a)
  have backgroundAnalytic (i : Fin m) : AnalyticOnNhd ℂ (fun z => D.background z i) D.domain := by
    intro z hz
    have onStrip : z ∈ interpolationStrip width := dDomain ▸ hz
    rw [bg]
    exact (E.background_analytic i _ (chartFit (ordinaryRange onStrip))).comp
      (O.holomorphic z (ordinaryDomain.symm ▸ onStrip))
  have boundRe (u : ℝ) (i : Fin m) :
      |P.referenceBackground u i| ≤ M ∧ |deriv (fun t => P.referenceBackground t i) u| ≤ M :=
    ⟨(realBound u i).1.trans (le_max_left _ _), (realBound u i).2.trans (le_max_left _ _)⟩
  have boundComplex (z : ℂ) (hz : z ∈ D.domain) (i : Fin m) : ‖D.background z i‖ ≤ M := by
    rw [bg]
    exact (complexBound _ (ordinaryRange (dDomain ▸ hz)) i).trans (le_max_right _ _)
  have oldPaid : P.start < P.anchor - B := by rw [startEq, anchorEq]; exact paidBack
  have inPaid : P.anchor - B ≤ s₀ := anchorEq.symm ▸ afterPaid
  have first : P.start ≤ s₀ := oldPaid.le.trans inPaid
  have both (u : ℝ) (past : s₀ < u) :=
    (RateThreshold.ready_append Hpath Hcontour).mp (ready u past)
  obtain ⟨L, const, poly, ang, exc⟩ := estimates a P D s₀ freeEq startEq anchorEq markEq whole dDomain
    backgroundAnalytic (BandDetermination.nativeStrip_realBackground D controls widthPositive (fun i =>
      ⟨(bounds i).1, (bounds i).2.1, (bounds i).2.2.1⟩)) boundRe boundComplex
    X q (freeEq.trans free) (anchorEq.trans mark) (markEq.trans uncapped) global small oldPaid inPaid
    ((le_max_left _ _).trans afterClock) afterOld (fun u past => (both u past).1)
  have pay (u : ℝ) (past : s₀ < u) :=
    numerical a P u (afterOld.trans_lt past) (both u past).2 (first.trans_lt past) freeEq (boundRe u)
  have errorBound (u : ℝ) (past : s₀ < u) := errors u (((le_max_right _ _).trans afterClock).trans_lt past)
  obtain ⟨V, start, weightEq, constantEq, errorEq, epsilonEq, orderEq, powerEq, bufferEq, _, logRegion⟩ :=
    contour L const.le poly.le s₀ s le_rfl cut (first.trans cut.le)
      (fun r j positive _ => dominance r j positive)
      (fun u past => ang.symm ▸ (errorBound u past).1)
      (fun u past i => (le_max_left _ _).trans ((pay u past).1 i).1)
      (fun u past i j ordered => (le_max_left _ _).trans ((pay u past).2 i j ordered).1)
      (fun u past i => ((pay u (cut.trans past)).1 i).2) gap
      (fun u past i j ordered => ((pay u past).2 i j ordered).2)
      (fun u past => by rw [ang, exc]; exact (errorBound u (cut.trans past)).2)
  have geometryDet : V.geometry.determination = fun _ _ => D := by
    funext σ j
    exact V.determination σ j
  have wide (i : Fin m) (u : ℝ) (past : s₀ < u) : max 1 (2 * 4 / width) ≤ P.rate i u := by
    have level := ((pay u past).1 i).1
    have rate := (L.first_bounds i u past).1
    have slope := ((pay u past).1 i).2
    apply max_le (by linarith only [slope])
    have budget : 16 / width + 1 ≤ large := le_max_right _ _
    have cast : (2 * 4 / width : ℝ) = 8 / width := by ring
    have twice : 16 / width = 2 * (8 / width) := by ring
    rw [twice] at budget
    rw [cast]
    linarith only [budget.trans level, rate]
  have narrow (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (V.geometry.room sign j).domain) :
      |z.im| < width / 2 := by
    have inRoom := V.broad_range sign j hz
    have size := wide j z.re inRoom.1
    have positive : 0 < P.rate j z.re := (L.positive j z.re inRoom.1).2
    have paid := (div_le_iff₀ widthPositive).mp ((le_max_right 1 _).trans size)
    have height : 4 / P.rate j z.re ≤ width / 2 := by
      apply (div_le_iff₀ positive).mpr
      linarith only [paid]
    exact inRoom.2.trans_le height
  obtain ⟨T, evaluation, path, ordinary, work, startT, weightT, sideT, eps, constantT, errorT,
    orderT, polyT, bufferT, shrinks, rooms, range, logs, lift, firstLift, cutoff⟩ :=
    preparedNativeChartTest (R := R) E core supplies P D V.geometry O rules geometryDet
      (fun _ hz => ordinaryDomain.symm ▸ dDomain ▸ hz)
      (fun _ hz => fit (ordinaryRange (ordinaryDomain ▸ hz)))
      (fun z _ => congrFun bg z) logRegion
      (by rw [anchorEq, start]; exact afterTune) (start.symm ▸ afterOrdinary)
      orderEq.ge V.side_weight V.epsilon_bound (by rw [V.side_power, bufferEq]; norm_num; linarith)
  refine ⟨T, evaluation, controls, ordinary, ?_, ?_, ?_, ?_, path.symm ▸ rules, fun l => ?_,
    work.trans (congrArg (· + R.backstep) start), startT.trans start, constantT.trans constantEq,
    weightT.trans weightEq, sideT.trans V.side_power, polyT.trans powerEq, ?_, ?_, eps.trans epsilonEq, rooms, ?_, ?_, lift,
    firstLift, cutoff⟩
  · rw [path]; exact freeEq
  · rw [path]; exact startEq
  · rw [path]; exact anchorEq
  · rw [path]; exact markEq
  · rw [path]; exact freeReal l
  · rw [errorT, errorEq, ang, exc]
  · rw [bufferT, bufferEq]; decide
  · intro sign j z hz
    exact ⟨narrow sign j z ((shrinks sign j).2 hz), range sign j z hz, logs sign j z hz⟩
  · intro i
    refine ⟨?_, (bounds i).1, (bounds i).2.2.2.trans (le_max_left _ _), ?_⟩
    · rw [path]; exact (bounds i).2.2.1
    · rw [(bounds i).2.1, bg, ordinary]

#print axioms controlledFamily_selectedNativeContours

end Hilbert16.CleanRoom
