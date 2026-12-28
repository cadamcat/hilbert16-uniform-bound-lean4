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
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartPathDerivBound
import Hilbert16.OneRateLayers.PathSupply.Pending.LateOrdinaryTest
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ContinuationContours
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RetainedGeometry
import Hilbert16.TerminalAtlas.Pending.InitialChartData.StripFamily
/-! # Later controlled tests retaining the selected chart path -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- A supplied chart test continues to every later request, on the same
functions, with controlled ordinary jets and retained good contours and collars. -/
theorem continuedFamily {R W : PacketRequest m n k b} (hm : 0 < m)
    (t : PacketTest F n b R) (lift : Bool → Fin m → FlagLift F)
    (hs : SuppliedTest E t lift) (hfree : FollowsFreeRules t.path)
    (hlater : LaterRequestExtension R W) :
    ∃ Tf : ControlledPacketTests F b W Unit,
      (Tf.test ()).path = t.path ∧ SamePacketPath t (Tf.test ()) ∧ t.workingAnchor ≤ (Tf.test ()).workingAnchor ∧
      (∀ i, SuppliedTest E (Tf.test i) (fun _ j => flagBandLift (Tf.test i).path j)) ∧
      (∀ i, ChartTestRooms E (Tf.test i)) ∧
      (∀ i sign j z, z ∈ ((Tf.test i).geometry.room sign j).domain →
        ChartLogRegion (Tf.test i).path j z) ∧
      (∀ sign j, j ∈ R.retainedJoins →
        (Tf.test ()).geometry.epsilon j = t.geometry.epsilon j ∧
        ∀ u, ((Tf.test ()).geometry.room sign j).start < u →
          (t.geometry.room sign j).start < u →
          ((Tf.test ()).geometry.room sign j).good u = (t.geometry.room sign j).good u) ∧
      (∀ sign j, j ∈ R.retainedJoins → ∀ z ∈ ((Tf.test ()).geometry.room sign j).collar,
        (t.geometry.room sign j).start < z.re → z ∈ (t.geometry.room sign j).collar) := by
  classical
  obtain ⟨-, heps, Cx, hdet⟩ := hs
  obtain ⟨S₁, H, G₁, hOldStartLeG₁, hOldConst, hG₁det, hG₁order, hG₁weight,
    hG₁power, hG₁epsilon, hRetainedEps, hRetainedGood₀, hG₁range, hG₁cut, hG₁low⟩ :=
    continuationContours hm t Cx heps hdet hlater
  let joins := R.retainedJoins
  obtain ⟨S₂, hS₂⟩ := chartRooms_logRegion G₁ hG₁det hG₁low
  let S₃ : ℝ := G₁.commonStart
  have hgerm : (fun j => (b j : ℂ)) ∈ W.ordinary.larger :=
    W.ordinary.closure_inside (subset_closure W.ordinary.contains_germ)
  obtain ⟨S₄, δ, hδ, hnear⟩ := Cx.ordinary_near W.ordinary.larger W.ordinary.larger_open hgerm
  obtain ⟨Sder, δder, Dder, hδder, hDder_nonneg, hDder⟩ := Cx.deriv_bounded_near
  obtain ⟨O₀, hO₀v, -, -⟩ := Cx.ordinary W.jetOrder 0
  obtain ⟨O, hOv, hOs, -, -, ⟨Mo, hMo⟩, ⟨μ, hμ⟩⟩ := OrdinaryTest.exists_late O₀ S₁
  have hOf : O.value = t.ordinary.value := hOv.trans hO₀v
  have hwidthPositive : 0 < min (min δ δder) O.halfWidth :=
    lt_min (lt_min hδ hδder) O.halfWidth_positive
  have hthin_ev : ∀ᶠ u in atTop, ∀ j : Fin m,
      G₁.constant / t.path.rate j u < min (min δ δder) O.halfWidth / 2 := by
    refine eventually_all.2 fun j => ?_
    have h0 : Tendsto (fun u => G₁.constant / t.path.rate j u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (H.rate_diverges j)
    exact (tendsto_order.1 h0).2 _ (half_pos hwidthPositive)
  obtain ⟨S₅, hS₅⟩ := eventually_atTop.1 hthin_ev
  obtain ⟨S₆, -, hbg⟩ := Cx.backgrounds W.taylorOrder S₁
  choose cb hcbdom hcbval hcbref using hbg
  set S := max (max (max (max S₂ S₃) (max S₄ S₅)) (max S₆ (max G₁.commonStart O.start))) Sder + 1
    with hS
  have hS_ge : S₂ < S ∧ S₃ < S ∧ S₄ < S ∧ S₅ < S ∧ S₆ < S ∧ O.start < S ∧
      G₁.commonStart < S := by
    have a1 := le_max_left S₂ S₃; have a2 := le_max_right S₂ S₃
    have a3 := le_max_left S₄ S₅; have a4 := le_max_right S₄ S₅
    have a5 := le_max_left (max S₂ S₃) (max S₄ S₅); have a6 := le_max_right (max S₂ S₃) (max S₄ S₅)
    have a7 := le_max_left S₆ (max G₁.commonStart O.start)
    have a8 := le_max_right S₆ (max G₁.commonStart O.start)
    have a9 := le_max_right G₁.commonStart O.start
    have a10 := le_max_left G₁.commonStart O.start
    have b1 := le_max_left (max (max S₂ S₃) (max S₄ S₅)) (max S₆ (max G₁.commonStart O.start))
    have b2 := le_max_right (max (max S₂ S₃) (max S₄ S₅)) (max S₆ (max G₁.commonStart O.start))
    have c1 := le_max_left (max (max (max S₂ S₃) (max S₄ S₅)) (max S₆ (max G₁.commonStart O.start)))
      Sder
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hS] <;> linarith
  have hSder : Sder < S := by
    have c2 := le_max_right (max (max (max S₂ S₃) (max S₄ S₅)) (max S₆ (max G₁.commonStart O.start)))
      Sder
    rw [hS]; linarith
  have hSG₁ : G₁.commonStart ≤ S := hS_ge.2.2.2.2.2.2.le
  have hOldStartLeS : t.geometry.commonStart ≤ S := hOldStartLeG₁.trans hSG₁
  have hRetainedGood : ∀ sign j, j ∈ joins → ∀ u, S < u →
      (G₁.room sign j).good u = (t.geometry.room sign j).good u :=
    fun sign j hj u hu => hRetainedGood₀ sign j hj u (hSG₁.trans_lt hu)
  obtain ⟨G, hGs, hGd, hGc, hGw, hGp, hGe, hGerr, hGj, hGpl, hGb, hGr,
    hGrStart, hGrLowerZero, hGwidthLe, hGwidthOld, hGdom⟩ :=
    Retained.exists_retainedCollars G₁ t.geometry joins S hSG₁ hOldStartLeS
      hOldConst hRetainedEps hRetainedGood
  have hGdet : ∀ sign j, G.determination sign j = (chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic) := fun sign j => by
    rw [hGd]; exact hG₁det sign j
  have hGgood : ∀ sign j, (G.room sign j).good = (G₁.room sign j).good :=
    fun sign j => (hGr sign j).1
  have hGside : ∀ sign j, (G.room sign j).side = (G₁.room sign j).side :=
    fun sign j => (hGr sign j).2.1
  have hGsideWidth : ∀ sign j, (G.room sign j).sideWidth = (G₁.room sign j).sideWidth :=
    fun sign j => (hGr sign j).2.2.1
  have hGupper : ∀ sign j, (G.room sign j).upper = (G₁.room sign j).upper :=
    fun sign j => (hGr sign j).2.2.2
  have hGlowerZero : ∀ sign j, j.val = 0 →
      (G.room sign j).lower = (G₁.room sign j).lower := hGrLowerZero
  have hroom : ∀ sign j z, z ∈ (G.room sign j).domain →
      z ∈ (G₁.room sign j).domain ∧ S < z.re := fun sign j z hz => by
    have hdom₁ := hGdom sign j hz
    have hstart := hz.1
    rw [hGrStart sign j] at hstart
    exact ⟨hdom₁, hstart⟩
  have hroomWC : ∀ sign j z, z ∈ (G.room sign j).domain →
      z ∈ angularRange t.path j Cx.width S₁ := fun sign j z hz =>
    hG₁range sign j (hroom sign j z hz).1
  have hthinz_half : ∀ sign j z, z ∈ (G.room sign j).domain →
      |z.im| < min (min δ δder) O.halfWidth / 2 := by
    intro sign j z hz
    have h1 := G.angular_width sign j z hz
    rw [hGc] at h1
    exact lt_of_le_of_lt h1 (hS₅ z.re (by linarith [hS_ge.2.2.2.1, (hroom sign j z hz).2]) j)
  have hthinz : ∀ sign j z, z ∈ (G.room sign j).domain →
      |z.im| < min (min δ δder) O.halfWidth :=
    fun sign j z hz => (hthinz_half sign j z hz).trans (half_lt_self hwidthPositive)
  set a' := S + W.backstep with ha'
  have ha'1 : t.workingAnchor ≤ a' := by
    have hback : R.backstep ≤ W.backstep := hlater.1.2.2.2.2.2.2.2.2.2.2.1
    linarith [t.geometry_backstep]
  let t' : PacketTest F n b W :=
    { path := t.path
      ordinary := O
      workingAnchor := a'
      working_anchor_after_tuning := t.working_anchor_after_tuning.trans ha'1
      geometry := G
      geometry_order := by rw [hGj]; exact hG₁order
      side_weight_guard := by rw [hGw]; exact hG₁weight
      join_epsilon_guard := fun j => by
        rw [hGe]; exact (hG₁epsilon j).1
      full_ordinary_range := fun sign j z hz _ => by
        have hth := hthinz sign j z hz
        have hre := (hroom sign j z hz).2
        refine ⟨O.forward_domain z (by linarith [hS_ge.2.2.2.2.2.1]) (lt_of_lt_of_le hth
          (min_le_right _ _)), ?_⟩
        rw [hOf]
        exact (hnear z (by linarith [hS_ge.2.2.1])
          (lt_of_lt_of_le hth ((min_le_left _ _).trans (min_le_left _ _)))).2
      backstep_room := by linarith [hS_ge.2.2.2.2.2.1]
      path_backstep := by
        have := G.path_start
        rw [hGs] at this
        linarith
      geometry_backstep := by rw [hGs, ha']; ring }
  have hrooms : ChartTestRooms E t' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign j z _ l
      change (G.determination sign j).background z l = E.background (O.value z) l
      rw [hGdet, hOf]; rfl
    · intro sign j u hu
      change (G.room sign j).start < u at hu
      rw [hGrStart sign j] at hu
      obtain ⟨h1, h2⟩ := hG₁cut sign j u (lt_of_le_of_lt hSG₁ hu)
      change (G.room sign j).upper u ≤ (G.room sign j).side u + 2 * (G.room sign j).sideWidth u ∧
        (G.room sign j).sideWidth u ≤
          2 / (G.constant * t.path.rate j u * (1 + t.path.referenceLog j u) ^ G.bufferPower)
      rw [hGupper sign j, hGsideWidth sign j, hGside sign j, hGc, hGb]
      exact ⟨h1, h2⟩
    · change G.sidePower + 2 ≤ (G.bufferPower : ℝ)
      rw [hGp, hGb]
      exact hG₁power
    · intro sign j hj u hu
      change (G.room sign j).start < u at hu
      rw [hGrStart sign j] at hu
      change -(1 / t.path.rate j u) ≤ (G.room sign j).lower u
      rw [hGlowerZero sign j hj]
      exact hG₁low sign j hj u (lt_of_le_of_lt hSG₁ hu)
  have hfa : AnalyticOnNhd ℂ t'.ordinary.value Cx.region := by
    change AnalyticOnNhd ℂ O.value _; rw [hOf]; exact Cx.analytic
  have hdet' : ∀ sign j, t'.geometry.determination sign j =
      chartDetermination E t'.path t'.ordinary.value Cx.region Cx.region_open hfa := by
    intro sign j
    change G.determination sign j = _
    rw [hGdet sign j]
    exact chartDetermination_congr E t.path hOf.symm rfl _ _ _ _
  have hlog' : ∀ sign j z, z ∈ (t'.geometry.room sign j).domain → ChartLogRegion t'.path j z :=
    fun sign j z hz => hS₂ sign j z (hroom sign j z hz).1
      (by linarith [(hroom sign j z hz).2, hS_ge.1])
  have hcdom : ∀ sign j l, (t'.geometry.room sign j).domain ⊆ (cb j l).domain := by
    intro sign j l z hz
    apply hcbdom j l
    have hw := hroomWC sign j z hz
    exact ⟨by linarith [(hroom sign j z hz).2, hS_ge.2.2.2.2.1], hw.2⟩
  have hcval : ∀ sign j l, Set.EqOn (cb j l).value
      (fun z => (t'.geometry.determination sign j).background z l)
      (t'.geometry.room sign j).domain := by
    intro sign j l z hz
    have hw := hroomWC sign j z hz
    rw [hcbval j l ⟨by linarith [(hroom sign j z hz).2, hS_ge.2.2.2.2.1], hw.2⟩]
    change _ = (G.determination sign j).background z l
    rw [hGdet]; rfl
  have ordinaryTaylor := t'.ordinaryDerivativeTaylor_of_derivativeHalfStrip Sder δder S
    hδder hDder_nonneg (max_lt hSder hS_ge.2.2.2.2.2.1)
    (fun z hz hw => by change ‖deriv O.value z‖ ≤ Dder; rw [hOf]; exact hDder z hz hw)
    (fun sign j z hz => ⟨(hroom sign j z hz).2.le, (hthinz_half sign j z hz).le.trans
      (div_le_div_of_nonneg_right (min_le_min (min_le_right δ δder) le_rfl) (by norm_num))⟩)
  obtain ⟨Tf, hTf⟩ := singleFamily_of_derivativeStrip t' hfree H Mo hMo μ hμ
    (fun _ j l => cb j l) hcdom hcval (fun _ j l u => hcbref j l u)
    Sder δder Dder
    (fun z hz hw => by change ‖deriv O.value z‖ ≤ Dder; rw [hOf]; exact hDder z hz hw)
    (by change O.start ≤ G.commonStart; rw [hGs]; exact hS_ge.2.2.2.2.2.1.le)
    (fun sign j z hz => by
      have hre := (hroom sign j z hz).2
      have hthin := hthinz sign j z hz
      exact ⟨by linarith [hSder],
        lt_of_lt_of_le hthin ((min_le_left _ _).trans (min_le_right _ _)),
        lt_of_lt_of_le hthin (min_le_right _ _)⟩) ordinaryTaylor
  have hTf' : Tf.test () = t' := congrFun hTf ()
  have selectedOld : SuppliedTest E t' (fun _ j => flagBandLift t'.path j) := by
    refine ⟨rfl, ?_, ?_⟩
    · intro j
      change G.epsilon j ≤ 1 / 2
      rw [hGe]
      exact (hG₁epsilon j).2
    · obtain ⟨Cx', hCx'⟩ := Cx.congr
        (show t.ordinary.value = t'.ordinary.value from hOf.symm)
      refine ⟨Cx', fun sign j => ?_⟩
      rw [hdet' sign j]
      exact chartDetermination_congr E t'.path rfl hCx'.symm _ _ _ _
  refine ⟨Tf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hTf']
  · rw [hTf']
    exact ⟨rfl, rfl, rfl, rfl, rfl, hOf.symm⟩
  · rw [hTf']
    exact ha'1
  · intro i
    cases i
    rw [hTf']
    exact selectedOld
  · intro i
    cases i
    rw [hTf']
    exact hrooms
  · intro i
    cases i
    rw [hTf']
    exact hlog'
  · intro sign j hj
    rw [hTf']
    refine ⟨?_, fun u hu _ => ?_⟩
    · change G.epsilon j = _
      rw [hGe]
      exact hRetainedEps j hj
    · change (G.room sign j).good u = _
      change (G.room sign j).start < u at hu
      rw [hGrStart sign j] at hu
      rw [hGgood sign j]
      exact hRetainedGood sign j hj u hu
  · intro sign j hj z hz hOld
    rw [hTf'] at hz
    change z ∈ (G.room sign j).collar at hz
    apply collar_mem_of_good_width (G.room sign j) (t.geometry.room sign j) z _
      (hGwidthOld sign j hj z.re) hz hOld
    rw [hGgood sign j]
    apply hRetainedGood sign j hj z.re
    have h := hz.1.1
    rwa [hGrStart sign j] at h

end Hilbert16.TerminalAtlas.InitialChartData
