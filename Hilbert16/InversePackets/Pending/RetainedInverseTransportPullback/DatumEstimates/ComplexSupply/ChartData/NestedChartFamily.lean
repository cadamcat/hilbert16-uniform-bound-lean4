import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorDisks
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.NestedContinuationGeometry
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartPathDerivBound
import Hilbert16.OneRateLayers.PathSupply.Pending.LateOrdinaryTest
import Hilbert16.TerminalAtlas.Pending.InitialChartData.StripFamily
/-! # Controlled chart families on nested later bands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.LocalElimination Hilbert16.TerminalAtlas.InitialChartData

open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
  {R W : PacketRequest m n k b}

/-- The same complete chart path serves a later controlled request on
bands nested inside the original bands, retaining the old join collars.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:34–77,108–122. -/
theorem exists_nestedChartFamily (t : PacketTest F n b R) (rules : FollowsFreeRules t.path)
    (oldRooms : ChartTestRooms E t) (oldHalf : ∀ j, t.geometry.epsilon j ≤ 1 / 2)
    (oldCx : ChartPathContext E t.path t.ordinary.value)
    (oldDet : ∀ sign j, t.geometry.determination sign j =
      chartDetermination E t.path t.ordinary.value oldCx.region oldCx.region_open oldCx.analytic)
    (fitLater : LaterRequestExtension R W) :
    ∃ (next : PacketTest F n b W) (family : ControlledPacketTests F b W Unit),
      family.test = (fun _ => next) ∧
      ChartTestRooms E next ∧
      next.path = t.path ∧ next.ordinary.value = t.ordinary.value ∧
      t.workingAnchor ≤ next.workingAnchor ∧
      (∀ j, next.geometry.epsilon j ≤ 1 / 2) ∧
      (∃ Cx : ChartPathContext E next.path next.ordinary.value, ∀ sign j,
        next.geometry.determination sign j =
          chartDetermination E next.path next.ordinary.value Cx.region Cx.region_open Cx.analytic) ∧
      (∀ sign j, (next.geometry.room sign j).domain ⊆ (t.geometry.room sign j).domain) ∧
      (∀ sign j z, z ∈ (next.geometry.room sign j).domain →
        next.ordinary.value z ∈ E.domain ∧ ChartLogRegion next.path j z) ∧
      (∀ sign j, j ∈ R.retainedJoins →
        next.geometry.epsilon j = t.geometry.epsilon j ∧
        ∀ u, (next.geometry.room sign j).start < u →
          (next.geometry.room sign j).good u = (t.geometry.room sign j).good u) ∧
      (∀ sign j, j ∈ R.retainedJoins →
        (next.geometry.room sign j).collar ⊆ (t.geometry.room sign j).collar) := by
  classical
  obtain ⟨S, _, ⟨H⟩⟩ := oldCx.estimates (W.jetOrder + W.taylorOrder) t.geometry.commonStart
  have germ : (fun j => (b j : ℂ)) ∈ W.ordinary.larger :=
    W.ordinary.closure_inside (subset_closure W.ordinary.contains_germ)
  have chartGerm : (fun j => (b j : ℂ)) ∈ E.domain :=
    E.ball_domain b (Metric.mem_ball_self E.radius_positive)
  obtain ⟨Snear, δnear, nearPos, near⟩ := oldCx.ordinary_near
    (W.ordinary.larger ∩ E.domain) (W.ordinary.larger_open.inter E.domain_open)
    ⟨germ, chartGerm⟩
  obtain ⟨Slog, logRegion⟩ := chartRooms_logRegion t.geometry oldDet
    (fun sign j zero u after =>
      oldRooms.2.2.2 sign j zero u (by simpa only [t.geometry.common_start] using after))
  obtain ⟨Sder, δder, Kder, derPos, derNonneg, derBound⟩ := oldCx.deriv_bounded_near
  obtain ⟨O₀, O₀val, _, _⟩ := oldCx.ordinary W.jetOrder S
  obtain ⟨O, Oval, _, _, _, ⟨M, bounded⟩, ⟨μ, small⟩⟩ := OrdinaryTest.exists_late O₀ S
  have value : O.value = t.ordinary.value := Oval.trans O₀val
  obtain ⟨Sbg, _, controls⟩ := oldCx.backgrounds W.taylorOrder S
  choose B bgDomain bgValue bgReference using controls
  have widthPositive : 0 < min (min δnear δder) O.halfWidth :=
    lt_min (lt_min nearPos derPos) O.halfWidth_positive
  have thin : ∀ᶠ u : ℝ in atTop, ∀ j : Fin m,
      2 / t.path.rate j u < min (min δnear δder) O.halfWidth / 2 := by
    refine eventually_all.2 fun j => ?_
    have limit : Tendsto (fun u => (2 : ℝ) / t.path.rate j u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (H.rate_diverges j)
    exact limit.eventually (Iio_mem_nhds (half_pos widthPositive))
  obtain ⟨Sthin, thinAt⟩ := eventually_atTop.1 thin
  let stripFloor := max (max Snear Sder) (max (max Sthin Sbg) O.start)
  let floor := max stripFloor Slog
  have afterStrip : stripFloor ≤ floor := le_max_left _ _
  have afterLog : Slog ≤ floor := le_max_right _ _
  have afterNear : Snear ≤ floor := (le_max_left _ _).trans ((le_max_left _ _).trans afterStrip)
  have afterDer : Sder ≤ floor := (le_max_right _ _).trans ((le_max_left _ _).trans afterStrip)
  have afterOrd : O.start ≤ floor := (le_max_right _ _).trans ((le_max_right _ _).trans afterStrip)
  have afterThin : Sthin ≤ floor :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans afterStrip))
  have afterBg : Sbg ≤ floor :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans afterStrip))
  obtain ⟨G, lateG, startG, _, detG, orderG, weightG, powerG, epsG, inside, cut, eps, good, collar⟩ :=
    initialChart_nestedContinuationGeometry t H oldCx.width_large oldDet oldHalf fitLater (floor + 1)
  have floorG : floor ≤ G.commonStart := (le_add_of_nonneg_right zero_le_one).trans lateG
  have forward (sign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ (G.room sign j).domain) :
      floor < z.re := by
    have h := hz.1
    rw [G.common_start] at h
    exact floorG.trans_lt h
  have narrowHalf (sign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ (G.room sign j).domain) :
      |z.im| < min (min δnear δder) O.halfWidth / 2 :=
    (inside sign j z hz).2.2.trans_lt (thinAt z.re (afterThin.trans (forward sign j hz).le) j)
  have narrow (sign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ (G.room sign j).domain) :
      |z.im| < min (min δnear δder) O.halfWidth :=
    (narrowHalf sign j hz).trans (half_lt_self widthPositive)
  let anchor := G.commonStart + W.backstep
  have oldAnchor : t.workingAnchor ≤ anchor := by
    have hback : R.backstep ≤ W.backstep := fitLater.1.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [anchor]
    linarith [t.geometry_backstep]
  let next : PacketTest F n b W := {
    path := t.path
    ordinary := O
    workingAnchor := anchor
    working_anchor_after_tuning := t.working_anchor_after_tuning.trans oldAnchor
    geometry := G
    geometry_order := orderG.ge
    side_weight_guard := weightG
    join_epsilon_guard := fun j => (epsG j).1
    full_ordinary_range := fun sign j z hz _ => by
      have hfront := forward sign j hz
      have hwidth := narrow sign j hz
      refine ⟨O.forward_domain z (afterOrd.trans_lt hfront)
        (hwidth.trans_le (min_le_right _ _)), ?_⟩
      rw [value]
      exact (near z (afterNear.trans_lt hfront)
        (hwidth.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).2.1
    backstep_room := by dsimp only [anchor]; linarith [afterOrd.trans floorG]
    path_backstep := by dsimp only [anchor]; linarith [G.path_start]
    geometry_backstep := by dsimp only [anchor]; ring }
  have nextRooms : ChartTestRooms E next := by
    refine ⟨?_, ?_, powerG, ?_⟩
    · intro sign j z _ l
      change (G.determination sign j).background z l = E.background (O.value z) l
      rw [detG sign j, value]
      rfl
    · intro sign j u hu
      change (G.room sign j).start < u at hu
      rw [G.common_start] at hu
      exact (cut sign j u hu).2
    · intro sign j hj u hu
      change (G.room sign j).start < u at hu
      rw [G.common_start] at hu
      have hold' : (t.geometry.room sign j).start < u := by
        rw [t.geometry.common_start]
        exact startG.trans_lt hu
      exact (oldRooms.2.2.2 sign j hj u hold').trans (cut sign j u hu).1
  have backgroundRange (sign : Bool) (j : Fin m) {z : ℂ}
      (hz : z ∈ (G.room sign j).domain) : z ∈ angularRange t.path j oldCx.width Sbg :=
    ⟨afterBg.trans_lt (forward sign j hz), (inside sign j z hz).2.1.2⟩
  have Bdom (sign : Bool) (j l : Fin m) : (G.room sign j).domain ⊆ (B j l).domain :=
    fun _ hz => bgDomain j l (backgroundRange sign j hz)
  have Bval (sign : Bool) (j l : Fin m) :
      EqOn (B j l).value (fun z => (G.determination sign j).background z l)
        (G.room sign j).domain := by
    intro z hz
    rw [bgValue j l (backgroundRange sign j hz), detG sign j]
    rfl
  have ordinaryTaylor := next.ordinaryDerivativeTaylor_of_derivativeHalfStrip Sder δder (floor + 1)
    derPos derNonneg (lt_of_le_of_lt (max_le afterDer afterOrd) (lt_add_one _))
    (fun z hz hw => by change ‖deriv O.value z‖ ≤ Kder; rw [value]; exact derBound z hz hw)
    (fun sign j z hz => by
      refine ⟨lateG.trans ?_, (narrowHalf sign j hz).le.trans
        (div_le_div_of_nonneg_right (min_le_min (min_le_right δnear δder) le_rfl) (by norm_num))⟩
      have front := hz.1
      rw [G.common_start] at front
      exact front.le)
  obtain ⟨family, familyTest⟩ := singleFamily_of_derivativeStrip next (rules) H
    M bounded μ small (fun _ j l => B j l) Bdom Bval (fun _ => bgReference)
    Sder δder Kder (fun z hz hw => by
      change ‖deriv O.value z‖ ≤ Kder
      rw [value]
      exact derBound z hz hw)
    (afterOrd.trans floorG) (fun sign j z hz =>
      ⟨afterDer.trans_lt (forward sign j hz),
        (narrow sign j hz).trans_le ((min_le_left _ _).trans (min_le_right _ _)),
        (narrow sign j hz).trans_le (min_le_right _ _)⟩) ordinaryTaylor
  obtain ⟨Cx, region⟩ := oldCx.congr value.symm
  have nextDet (sign : Bool) (j : Fin m) : next.geometry.determination sign j =
      chartDetermination E next.path next.ordinary.value Cx.region Cx.region_open Cx.analytic :=
    (detG sign j).trans (chartDetermination_congr E t.path value.symm region.symm
      oldCx.region_open Cx.region_open oldCx.analytic Cx.analytic)
  refine ⟨next, family, familyTest, nextRooms, rfl, value, oldAnchor, fun j => (epsG j).2,
    ⟨Cx, nextDet⟩, fun sign j z hz => (inside sign j z hz).1, ?_, ?_, collar⟩
  · intro sign j z hz
    have hfront := forward sign j hz
    exact ⟨by
      change O.value z ∈ E.domain
      rw [value]
      exact (near z (afterNear.trans_lt hfront)
        ((narrow sign j hz).trans_le ((min_le_left _ _).trans (min_le_left _ _)))).2.2,
      logRegion sign j z (inside sign j z hz).1 (afterLog.trans_lt hfront)⟩
  · intro sign j hj
    refine ⟨eps j hj, fun u hu => good sign j hj u ?_⟩
    rwa [G.common_start sign j] at hu

#print axioms exists_nestedChartFamily

end Hilbert16.InversePackets.DatumEstimates
