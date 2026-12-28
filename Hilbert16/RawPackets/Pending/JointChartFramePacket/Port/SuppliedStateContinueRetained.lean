import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorDisks
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ControlledPacketStartRestriction
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftVertical
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OneRateLayers.PathSupply.Pending.BandCompatibleConst
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartFamilyEvaluation
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartPathDerivBound
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
import Hilbert16.OneRateLayers.PathSupply.Pending.LateOrdinaryTest
import Hilbert16.OneRateLayers.PathSupply.Pending.PathThreshold
import Hilbert16.OneRateLayers.PathSupply.Pending.SingleTestFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedStateContinueRetained
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedTestStartRestriction
import Hilbert16.OneRateLayers.PathSupply.RetainedContours
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ChartRawCoveredRestriction
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ChartStartRestrictionGeometry
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Members
/-! # Chart path supply in a chart frame: `SuppliedStateContinueRetained`

The declarations of the chart path supply that read a chart dispersal, for a dispersal in a
chart frame (`FrameDispersal`). Source: `02-flags.tex:288–774`; `03-separation.tex:78–112`. -/

noncomputable section

namespace Hilbert16.RawPackets.FramePathSupply
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets
open Hilbert16.RawPackets.FramePathSupply
open private AngularGeometry.enlargeConstant AngularGeometry.exists_retainedCollars from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedStateContinueRetained

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/- Proof sketch. Follow the construction of `suppliedState_continue` (Continue.lean:39–304):
the same continued state `s'` (request `(X.plan R').working`, the retained contours of
`flag_retained_contours_of_compatible` with the old `ε` at retained joins, the late ordinary
test, the chart-cut geometry). Its base clauses are those proved there. Window:
`s'.request = (X.plan R').working`, so `(X.plan R').collar_window` (PlannedPacketRequest,
Blueprint/PacketData.lean:482) gives `R'.collarWindowConstant ≤ s'.request.collarWindowConstant`.
Retained collars: at a retained join the new room has the old `ε` and, beyond both starts, the
old good contour (`hjoins` of the retained contours); show that its collar width beyond the old
start is at most the old one (the collar widths are the contour construction's fixed multiples of
`ε_j / Λ_j²` on the same path; if the construction's constants differ, cut the new collar width to
`min` of the two, which keeps `collar_width_lower/upper/quarter` with the larger constant), and
`BandRoom.ordered` of the old room (FlagGeometry.lean:176–178) puts a point with
`|h − good| < width` and real part beyond the old start into the old domain, hence the old collar.
Request: `s'.request = (X.plan R').working` by construction (`rfl` on the continued state).
Source: 03-separation.tex:106–112,147–148,159–172,203–204; 02-flags.tex:581–597. -/
/-- `suppliedState_continue_retained` with the continued test ready for the members of the frame.
Source: `03-separation.tex:46–58,91–112,1211–1287`; `04-calculus.tex:34–77`. -/
theorem suppliedState_continue_retained_ready (X : FrameDispersal E)
    (s : PacketPathState X.core) (hs : SuppliedState X s) (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension s.request R') :
    ∃ s', SuppliedState X s' ∧ PathContinuation s R' s' ∧ s'.request = (X.plan R').working ∧
      ChartTestRooms E (s'.family.test ()) ∧ MemberReady X (s'.family.test ()) := by
  classical
  set t := s.family.test () with ht
  obtain ⟨hBG, hlift, heps, Cx, hdet⟩ := hs
  set W' := (X.plan R').working with hW'
  have hlater : LaterRequestExtension s.request W' := X.plan_later _ _ hr
  -- path estimates of the later order
  obtain ⟨S₁, hS₁, ⟨H⟩⟩ := Cx.estimates (W'.jetOrder + W'.taylorOrder) t.geometry.commonStart
  -- contours keeping the retained joins
  let joins := s.request.retainedJoins
  let ceil : Fin m → ℝ := fun j =>
    if j ∈ joins then t.geometry.epsilon j else min (W'.maximumJoinEpsilon j) (1 / 2)
  have hceil_pos : ∀ j, 0 < ceil j := by
    intro j
    by_cases hj : j ∈ joins
    · simp only [ceil, if_pos hj]; exact t.geometry.epsilon_positive j
    · simp only [ceil, if_neg hj]
      exact lt_min (W'.maximumJoinEpsilon_positive j) (by norm_num)
  have hceil_le : ∀ j, ceil j ≤ W'.maximumJoinEpsilon j ∧ ceil j ≤ 1 / 2 := by
    intro j
    by_cases hj : j ∈ joins
    · simp only [ceil, if_pos hj]
      exact ⟨(t.join_epsilon_guard j).trans (hlater.2.1 j hj), heps j⟩
    · simp only [ceil, if_neg hj]; exact ⟨min_le_left _ _, min_le_right _ _⟩
  have hdetD : ∀ sign j, t.geometry.determination sign j = (fun _ _ => chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic) sign j := hdet
  obtain ⟨WC, hWC⟩ := flag_retained_contours_of_compatible H Cx.width_large t.geometry hdetD
    W'.minimumSideWeight 2 W'.minimumSideWeight_positive ⟨le_rfl, by norm_num⟩ ceil hceil_pos
    joins (fun j hj => if_pos hj) (fun j _ => heps j) ⟨S₁, bandCompatible_of_const H⟩
  let Gwide := AngularGeometry.enlargeConstant WC.geometry
    (max WC.geometry.constant t.geometry.constant) (le_max_left _ _)
  -- the chart cut
  obtain ⟨G₁, hG₁s, hG₁d, hG₁w, hG₁p, hG₁e, hG₁c, hG₁err, hG₁j, hG₁pl, hG₁b, hG₁r, hG₁cut,
    hG₁low⟩ := AngularGeometry.exists_chartCut Gwide
  have hG₁det : ∀ sign j, G₁.determination sign j = (chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic) := fun sign j => by
    rw [hG₁d]
    exact WC.determination sign j
  -- the chart log region
  obtain ⟨S₂, hS₂⟩ := chartRooms_logRegion G₁ hG₁det hG₁low
  -- the ordinary function near the germ on a thin strip
  have hgerm : (fun j => (b j : ℂ)) ∈ W'.ordinary.larger :=
    W'.ordinary.closure_inside (subset_closure W'.ordinary.contains_germ)
  obtain ⟨S₄, δ, hδ, hnear⟩ := Cx.ordinary_near W'.ordinary.larger W'.ordinary.larger_open hgerm
  -- a bound on the ordinary derivative on a far thin half-strip
  obtain ⟨Sder, δder, Dder, hδder, hDder_nonneg, hDder⟩ := Cx.deriv_bounded_near
  -- an ordinary test of the later jet order with the same function, far out
  obtain ⟨O₀, hO₀v, -, -⟩ := Cx.ordinary W'.jetOrder 0
  obtain ⟨O, hOv, hOs, -, -, ⟨Mo, hMo⟩, ⟨μ, hμ⟩⟩ := OrdinaryTest.exists_late O₀ S₁
  have hOf : O.value = t.ordinary.value := hOv.trans hO₀v
  -- thin rooms
  have hwidthPositive : 0 < min (min δ δder) O.halfWidth :=
    lt_min (lt_min hδ hδder) O.halfWidth_positive
  have hthin_ev : ∀ᶠ u in atTop, ∀ j : Fin m,
      G₁.constant / t.path.rate j u < min (min δ δder) O.halfWidth / 2 := by
    refine eventually_all.2 fun j => ?_
    have h0 : Tendsto (fun u => G₁.constant / t.path.rate j u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (H.rate_diverges j)
    exact (tendsto_order.1 h0).2 _ (half_pos hwidthPositive)
  obtain ⟨S₅, hS₅⟩ := eventually_atTop.1 hthin_ev
  -- controlled chart backgrounds of the later Taylor order
  obtain ⟨S₆, -, hbg⟩ := Cx.backgrounds W'.taylorOrder S₁
  choose cb hcbdom hcbval hcbref using hbg
  obtain ⟨T₀, h1, h2, h3, h4, hdiv⟩ := exists_pathThreshold H
  let S₃ : ℝ := 0
  -- the common later start
  set S := max (max (max (max (max S₂ S₃) (max S₄ S₅)) (max S₆ (max G₁.commonStart O.start))) Sder)
      (t.workingAnchor - W'.backstep) + 1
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
    have c0 := le_max_left (max (max (max (max S₂ S₃) (max S₄ S₅)) (max S₆ (max G₁.commonStart O.start))) Sder) (t.workingAnchor - W'.backstep)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hS] <;> linarith
  have hSder : Sder < S := by
    have c2 := le_max_right (max (max (max S₂ S₃) (max S₄ S₅)) (max S₆ (max G₁.commonStart O.start)))
      Sder
    have c0 := le_max_left (max (max (max (max S₂ S₃) (max S₄ S₅)) (max S₆ (max G₁.commonStart O.start))) Sder) (t.workingAnchor - W'.backstep)
    rw [hS]; linarith
  have hSanchor : t.workingAnchor - W'.backstep < S := by
    have c3 := le_max_right (max (max (max (max S₂ S₃) (max S₄ S₅)) (max S₆ (max G₁.commonStart O.start))) Sder) (t.workingAnchor - W'.backstep)
    rw [hS]; linarith
  have hSG₁ : G₁.commonStart ≤ S := hS_ge.2.2.2.2.2.2.le
  have hS1leWC : S₁ ≤ WC.geometry.commonStart := by
    have h := WC.starts true ⟨0, X.nodes_pos⟩
    rw [WC.geometry.common_start true ⟨0, X.nodes_pos⟩] at h
    exact h
  have hOldStartLeG₁ : t.geometry.commonStart ≤ G₁.commonStart := by
    calc
      t.geometry.commonStart ≤ S₁ := hS₁
      _ ≤ WC.geometry.commonStart := hS1leWC
      _ = Gwide.commonStart := rfl
      _ = G₁.commonStart := hG₁s.symm
  have hOldStartLeS : t.geometry.commonStart ≤ S := hOldStartLeG₁.trans hSG₁
  have hGwideConst : Gwide.constant = max WC.geometry.constant t.geometry.constant := rfl
  have hOldConst : t.geometry.constant ≤ G₁.constant := by
    calc
      t.geometry.constant ≤ max WC.geometry.constant t.geometry.constant := le_max_right _ _
      _ = Gwide.constant := hGwideConst.symm
      _ = G₁.constant := hG₁c.symm
  have hRetainedEps : ∀ j, j ∈ joins → G₁.epsilon j = t.geometry.epsilon j := by
    intro j hj
    calc
      G₁.epsilon j = Gwide.epsilon j := congrFun hG₁e j
      _ = WC.geometry.epsilon j := rfl
      _ = t.geometry.epsilon j := (hWC j hj).1
  have hRetainedGood : ∀ sign j, j ∈ joins → ∀ u, S < u →
      (G₁.room sign j).good u = (t.geometry.room sign j).good u := by
    intro sign j hj u hu
    have hWCcommon : WC.geometry.commonStart < u := by
      calc
        WC.geometry.commonStart = Gwide.commonStart := rfl
        _ = G₁.commonStart := hG₁s.symm
        _ < u := lt_trans hS_ge.2.2.2.2.2.2 hu
    have hWCstart : (WC.geometry.room sign j).start < u := by
      rw [WC.geometry.common_start sign j]
      exact hWCcommon
    have hOldstart : (t.geometry.room sign j).start < u := by
      rw [t.geometry.common_start sign j]
      exact hOldStartLeS.trans_lt hu
    calc
      (G₁.room sign j).good u = (Gwide.room sign j).good u :=
        congrFun (hG₁r sign j).1 u
      _ = (WC.geometry.room sign j).good u := rfl
      _ = (t.geometry.room sign j).good u := (hWC j hj).2 sign u hWCstart
  obtain ⟨G, hGs, hGd, hGc, hGw, hGp, hGe, hGerr, hGj, hGpl, hGb, hGr,
    hGrStart, hGrLowerZero, hGwidthLe, hGwidthOld, hGdom⟩ :=
    AngularGeometry.exists_retainedCollars G₁ t.geometry joins S hSG₁ hOldStartLeS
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
  -- facts on the rooms of `G`
  have hroom : ∀ sign j z, z ∈ (G.room sign j).domain →
      z ∈ (G₁.room sign j).domain ∧ S < z.re := fun sign j z hz => by
    have hdom₁ := hGdom sign j hz
    have hstart := hz.1
    rw [hGrStart sign j] at hstart
    exact ⟨hdom₁, hstart⟩
  have hroomWC : ∀ sign j z, z ∈ (G.room sign j).domain →
      z ∈ angularRange t.path j Cx.width S₁ := fun sign j z hz =>
    WC.broad_range sign j ((hG₁r sign j).2 (hroom sign j z hz).1)
  have hthinz_half : ∀ sign j z, z ∈ (G.room sign j).domain →
      |z.im| < min (min δ δder) O.halfWidth / 2 := by
    intro sign j z hz
    have h1 := G.angular_width sign j z hz
    rw [hGc] at h1
    exact lt_of_le_of_lt h1 (hS₅ z.re (by linarith [hS_ge.2.2.2.1, (hroom sign j z hz).2]) j)
  have hthinz : ∀ sign j z, z ∈ (G.room sign j).domain →
      |z.im| < min (min δ δder) O.halfWidth :=
    fun sign j z hz => (hthinz_half sign j z hz).trans (half_lt_self hwidthPositive)
  -- the later working anchor and test
  set a' := S + W'.backstep with ha'
  have ha'1 : t.workingAnchor ≤ a' := by rw [ha']; linarith [hSanchor]
  let t' : PacketTest F n b W' :=
    { path := t.path
      ordinary := O
      workingAnchor := a'
      working_anchor_after_tuning := t.working_anchor_after_tuning.trans ha'1
      geometry := G
      geometry_order := by rw [hGj, hG₁j]; exact WC.order
      side_weight_guard := by rw [hGw, hG₁w]; exact WC.side_weight
      join_epsilon_guard := fun j => by
        rw [hGe, hG₁e]; exact (WC.epsilon_bound j).trans (hceil_le j).1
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
      geometry_backstep := by
        change G.commonStart = a' - W'.backstep
        rw [hGs, ha']
        ring }
  -- the chart rooms of the later test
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
      have hpower : G.sidePower = 2 := by
        calc
          G.sidePower = G₁.sidePower := hGp
          _ = Gwide.sidePower := hG₁p
          _ = WC.geometry.sidePower := rfl
          _ = 2 := WC.side_power
      have hbuffer : G.bufferPower = max Gwide.bufferPower 6 := by
        calc
          G.bufferPower = G₁.bufferPower := hGb
          _ = max Gwide.bufferPower 6 := hG₁b
      rw [hpower, hbuffer]
      have h6 : 6 ≤ max Gwide.bufferPower 6 := le_max_right _ _
      have h4 : 4 ≤ max Gwide.bufferPower 6 := by omega
      exact_mod_cast h4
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
  -- the one-member family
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
  have hstrip : ∀ (z : ℂ), t'.geometry.commonStart < z.re →
      |z.im| < t'.ordinary.halfWidth → z ∈ t'.ordinary.domain := by
    intro z hz hw
    refine O.forward_domain z ?_ hw
    have hz' : G.commonStart < z.re := hz
    rw [hGs] at hz'
    linarith [hS_ge.2.2.2.2.2.1]
  have hwidth : ∀ sign j z, z ∈ (t'.geometry.room sign j).domain →
      |z.im| < t'.ordinary.halfWidth :=
    fun sign j z hz => lt_of_lt_of_le (hthinz sign j z hz) (min_le_right _ _)
  have hder_growth : ∀ (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ (t'.geometry.room sign j).domain → T₀.Ready t'.path z.re →
      ‖deriv t'.ordinary.value z‖ ≤ Dder := fun sign j z hz _ => by
    change ‖deriv O.value z‖ ≤ Dder
    rw [hOf]
    exact hDder z (by linarith [(hroom sign j z hz).2, hSder])
      (lt_of_lt_of_le (hthinz sign j z hz) ((min_le_left _ _).trans (min_le_right _ _)))
  have hder_drift : ∀ (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ (t'.geometry.room sign j).domain → |z.im| ≤ 1 →
      ∀ r ∈ Set.Icc (0 : ℝ) 1,
        ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I) ∈ t'.ordinary.domain ∧
          ‖deriv t'.ordinary.value ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I)‖ ≤ Dder := by
    intro sign j z hz _ r hr
    have hre : ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I).re = z.re := by simp
    have him : ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I).im = r * z.im := by simp
    have hle : |r * z.im| ≤ |z.im| := by
      rw [abs_mul, abs_of_nonneg hr.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hr.2
    have hth := hthinz sign j z hz
    have hzre := (hroom sign j z hz).2
    refine ⟨O.forward_domain _ (by rw [hre]; linarith [hS_ge.2.2.2.2.2.1])
      (by rw [him]; exact lt_of_le_of_lt hle (lt_of_lt_of_le hth (min_le_right _ _))), ?_⟩
    change ‖deriv O.value _‖ ≤ Dder
    rw [hOf]
    exact hDder _ (by rw [hre]; linarith [hSder])
      (by
        rw [him]
        exact lt_of_le_of_lt hle
          (lt_of_lt_of_le hth ((min_le_left _ _).trans (min_le_right _ _))))
  have ordinaryTaylor := t'.ordinaryDerivativeTaylor_of_derivativeHalfStrip Sder δder S
    hδder hDder_nonneg (max_lt hSder hS_ge.2.2.2.2.2.1)
    (fun z hz hw => by change ‖deriv O.value z‖ ≤ Dder; rw [hOf]; exact hDder z hz hw)
    (fun sign j z hz => ⟨(hroom sign j z hz).2.le, (hthinz_half sign j z hz).le.trans
      (div_le_div_of_nonneg_right (min_le_min (min_le_right δ δder) le_rfl) (by norm_num))⟩)
  obtain ⟨Tf, hTf⟩ := exists_singleTestFamily t' (s.family.free_rules ()) T₀ h1 h2 h3 h4 hdiv Mo hMo μ hμ
    (fun _ j l => cb j l) hcdom hcval (fun _ j l u => hcbref j l u) hstrip hwidth
    (OrdinaryRoomGrowth.of_deriv_bound (fun _ : Unit => t') T₀ G.bufferPower (fun _ => le_rfl)
      Dder (fun _ sign j z hz _ hr => hder_growth sign j z hz hr))
    (OrdinaryRoomDrift.of_vertical_deriv (fun _ : Unit => t') Dder
      (fun _ sign j z hz _ him r hr => hder_drift sign j z hz him r hr)) ordinaryTaylor
  have hTf' : Tf.test () = t' := congrFun hTf ()
  have hcontextBase : ∃ Cx' : ChartPathContext E t'.path t'.ordinary.value,
      ∀ sign j, t'.geometry.determination sign j =
        chartDetermination E t'.path t'.ordinary.value Cx'.region
          Cx'.region_open Cx'.analytic := by
    obtain ⟨Cx', hCx'⟩ := Cx.congr (show t.ordinary.value = t'.ordinary.value from hOf.symm)
    refine ⟨Cx', fun sign j => ?_⟩
    rw [hdet' sign j]
    exact chartDetermination_congr E t'.path rfl hCx'.symm _ _ _ _
  -- Both coverage thresholds apply to the same already constructed family.
  obtain ⟨Hc, hHc_cmp, hHc⟩ := X.family_coverage R' Tf (fun u => by
    cases u
    rw [hTf']
    exact hrooms)
  obtain ⟨Hm, hHm_cmp, hHm_cov⟩ := X.member_cover R' Unit Tf (fun u => by
    cases u
    rw [hTf']
    exact hrooms)
  have hready_ev : ∀ᶠ u in atTop, Hc.Ready t.path u := by
    have hfin : {e | e ∈ Hc.comparisons}.Finite := Hc.comparisons.finite_toSet
    have := (Filter.eventually_all_finite hfin).2 (fun e he => by
      have hdiv : Tendsto (e.1.eval t.path) atTop atTop := by
        rcases hHc_cmp e he with ⟨j, hj⟩ | ⟨i, j, hij, hj⟩
        · rw [hj]; exact H.diverges j
        · rw [hj]
          have h := H.gap_diverges i j hij
          refine h.congr fun u => ?_
          simp only [RateExpression.eval]; ring
      exact hdiv.eventually_ge_atTop e.2)
    exact this.mono fun u hu e he => hu e he
  obtain ⟨S₃c, hS₃c⟩ := eventually_atTop.1 hready_ev
  have hready_m_ev : ∀ᶠ u in atTop, Hm.Ready t.path u := by
    have hfin : {e | e ∈ Hm.comparisons}.Finite := Hm.comparisons.finite_toSet
    have := (Filter.eventually_all_finite hfin).2 (fun e he => by
      have hdiv_e : Tendsto (e.1.eval t.path) atTop atTop := by
        rcases hHm_cmp e he with ⟨j, hj⟩ | ⟨i, j, hij, hj⟩
        · rw [hj]; exact H.diverges j
        · rw [hj]
          have h := H.gap_diverges i j hij
          refine h.congr fun u => ?_
          simp only [RateExpression.eval]; ring
      exact hdiv_e.eventually_ge_atTop e.2)
    exact this.mono fun u hu e he => hu e he
  obtain ⟨S₃m, hS₃m⟩ := eventually_atTop.1 hready_m_ev
  set Snew := max G.commonStart (max S₃c S₃m) + 1 with hSnew_def
  have hSnew : G.commonStart ≤ Snew := by
    rw [hSnew_def]
    linarith [le_max_left G.commonStart (max S₃c S₃m)]
  have hSc : S₃c < Snew := by
    rw [hSnew_def]
    linarith [le_max_right G.commonStart (max S₃c S₃m), le_max_left S₃c S₃m]
  have hSm : S₃m < Snew := by
    rw [hSnew_def]
    linarith [le_max_right G.commonStart (max S₃c S₃m), le_max_right S₃c S₃m]
  have hSleSnew : S ≤ Snew := by rw [← hGs]; exact hSnew
  set anew := Snew + W'.backstep with hanew
  have ha'anew : a' ≤ anew := by rw [ha', hanew]; linarith [hSleSnew]
  obtain ⟨Q⟩ := controlledPacket_startRestriction_exists Tf
    (fun _ : Unit => Snew) (fun _ : Unit => anew)
    (fun u => by cases u; rw [hTf']; exact hSnew)
    (fun u => by cases u; rw [hTf']; exact ha'anew)
    (fun _ => by rw [hanew]; ring)
  let Uf := Q.family
  have hcut : PacketTestStartRestriction t' (Uf.test ()) Snew anew := by
    have h := Q.tests ()
    change PacketTestStartRestriction (Tf.test ()) (Uf.test ()) Snew anew at h
    rw [hTf'] at h
    exact h
  have hUPath : (Uf.test ()).path = t.path := hcut.path
  have hUValue : (Uf.test ()).ordinary.value = t.ordinary.value :=
    (congrArg OrdinaryTest.value hcut.ordinary).trans hOf
  have hsubset : ∀ sign j, ((Uf.test ()).geometry.room sign j).domain ⊆
      (t'.geometry.room sign j).domain := by
    intro sign j z hz
    rw [hcut.domains sign j] at hz
    exact hz.1
  obtain ⟨hroomsU, CxU, hdetU⟩ := chartRooms_context_of_startRestriction t'
    (Uf.test ()) Snew anew hcut hSnew hrooms hcontextBase
  have hlogU : ∀ sign j z, z ∈ ((Uf.test ()).geometry.room sign j).domain →
      ChartLogRegion (Uf.test ()).path j z := by
    intro sign j z hz
    rw [hUPath]
    exact hlog' sign j z (hsubset sign j hz)
  have hanchorCut : t'.workingAnchor ≤ (Uf.test ()).workingAnchor := by
    rw [hcut.anchor]
    exact ha'anew
  have hcov : ChartRawCovered X.core.toPacketAtlas (Uf.test ()) Hc :=
    chartRawCovered_of_rooms_subset X.core.toPacketAtlas t' (Uf.test ()) hcut.path
      (congrArg OrdinaryTest.value hcut.ordinary) hcut.ownerRegion_subset hanchorCut Hc (by
        rw [← hTf']
        exact hHc ())
  have hready' : ∀ sign j z, z ∈ ((Uf.test ()).geometry.room sign j).domain →
      Hc.Ready (Uf.test ()).path z.re := by
    intro sign j z hz
    rw [hcut.domains sign j] at hz
    rw [hUPath]
    exact hS₃c z.re (le_of_lt (hSc.trans hz.2))
  have hready_m' : ∀ sign j z, z ∈ ((Uf.test ()).geometry.room sign j).domain →
      Hm.Ready (Uf.test ()).path z.re := by
    intro sign j z hz
    rw [hcut.domains sign j] at hz
    rw [hUPath]
    exact hS₃m z.re (le_of_lt (hSm.trans hz.2))
  have hmready : MemberReady X (Uf.test ()) := by
    refine ⟨hlogU, fun c => ⟨Hm, ?_, hready_m'⟩⟩
    apply chartRawCovered_of_rooms_subset (X.member c).toPacketAtlas t' (Uf.test ())
      hcut.path (congrArg OrdinaryTest.value hcut.ordinary) hcut.ownerRegion_subset hanchorCut Hm
    rw [← hTf']
    exact hHm_cov c ()
  obtain ⟨Ev₀, hEv₀l, hEv₀c⟩ := X.chart_evaluation (X.ordinary_chart R') (Uf.test ())
    CxU.region_open CxU.analytic CxU.smallest_free hdetU hlogU Hc hcov hready'
  have hcovT : Uf.Covers (X.plan R').comparisons := by
    intro e he
    rw [X.plan_comparisons R'] at he
    cases he
  obtain ⟨Ev, ⟨Bd⟩, hEvl, hEvc⟩ :=
    X.chart_bounds R' Unit Uf hcovT (fun u => by cases u; exact hroomsU)
      (fun _ => Ev₀) (fun _ => hEv₀c)
  let s' : PacketPathState X.core :=
    { request := W'
      family := Uf
      evaluation := Ev
      bounds := Bd }
  have hlift' : (s'.evaluation ()).lift = fun _ j => flagBandLift (s'.family.test ()).path j := by
    change (Ev ()).lift = _
    rw [hEvl ()]
    exact hEv₀l
  refine ⟨s', ⟨hEvc (), hlift', ?_, ⟨CxU, hdetU⟩⟩,
    ⟨⟨(X.plan R').refines, hlater, X.plan_joins R', ?_, ?_, ?_, ?_⟩, ?_,
      (X.plan R').collar_window⟩, rfl, hroomsU, hmready⟩
  · intro j
    change (Uf.test ()).geometry.epsilon j ≤ 1 / 2
    rw [hcut.epsilon]
    change G.epsilon j ≤ 1 / 2
    rw [hGe, hG₁e]
    exact (WC.epsilon_bound j).trans (hceil_le j).2
  · change SamePacketPath t (Uf.test ())
    unfold SamePacketPath
    rw [hUPath]
    exact ⟨rfl, rfl, rfl, rfl, rfl, hUValue.symm⟩
  · change t.workingAnchor ≤ (Uf.test ()).workingAnchor
    rw [hcut.anchor]
    exact ha'1.trans ha'anew
  · change (Ev ()).lift = (s.evaluation ()).lift
    rw [hEvl (), hEv₀l, hlift, hUPath]
  · intro sign j hj
    change (Uf.test ()).geometry.epsilon j = t.geometry.epsilon j ∧
      ∀ u, ((Uf.test ()).geometry.room sign j).start < u → (t.geometry.room sign j).start < u →
        ((Uf.test ()).geometry.room sign j).good u = (t.geometry.room sign j).good u
    refine ⟨?_, fun u hu1 _ => ?_⟩
    · rw [hcut.epsilon]
      change G.epsilon j = _
      rw [hGe]
      exact hRetainedEps j (by simpa [joins] using hj)
    · rw [(hcut.rooms sign j).2.1]
      change (G.room sign j).good u = _
      rw [hGgood sign j]
      have hUstart : Snew < u := by
        rwa [(Uf.test ()).geometry.common_start sign j, hcut.start] at hu1
      have hSle : S ≤ Snew := by rw [← hGs]; exact hSnew
      exact hRetainedGood sign j (by simpa [joins] using hj) u
        (lt_of_le_of_lt hSle hUstart)
  · intro sign j hj z hz hOldStart
    have hzG : z ∈ (G.room sign j).collar := by
      change z ∈ ((Uf.test ()).geometry.room sign j).collar at hz
      rw [hcut.collars sign j] at hz
      exact hz.1
    have hS_z : S < z.re := by
      have hzStart := hzG.1.1
      rw [hGrStart sign j] at hzStart
      exact hzStart
    have hjjoins : j ∈ joins := by simpa [joins] using hj
    have hwidthOld : (G.room sign j).collarWidth z.re ≤
        (t.geometry.room sign j).collarWidth z.re := hGwidthOld sign j hjjoins z.re
    have hgoodOld : (G.room sign j).good z.re = (t.geometry.room sign j).good z.re := by
      calc
        (G.room sign j).good z.re = (G₁.room sign j).good z.re := congrFun (hGgood sign j) z.re
        _ = (t.geometry.room sign j).good z.re := hRetainedGood sign j hjjoins z.re hS_z
    have hclose : |signedHeight sign z - (t.geometry.room sign j).good z.re| <
        (t.geometry.room sign j).collarWidth z.re := by
      calc
        |signedHeight sign z - (t.geometry.room sign j).good z.re| =
            |signedHeight sign z - (G.room sign j).good z.re| := by rw [← hgoodOld]
        _ < (G.room sign j).collarWidth z.re := hzG.2
        _ ≤ (t.geometry.room sign j).collarWidth z.re := hwidthOld
    have hOldOrd := (t.geometry.room sign j).ordered z.re hOldStart
    have hOldSideWidth := (t.geometry.room sign j).side_positive z.re hOldStart
    have hOldDomain : z ∈ (t.geometry.room sign j).domain := by
      change (t.geometry.room sign j).start < z.re ∧
        (t.geometry.room sign j).lower z.re < signedHeight sign z ∧
        signedHeight sign z < (t.geometry.room sign j).upper z.re
      refine ⟨hOldStart, ?_, ?_⟩
      · have h := (abs_lt.mp hclose).1
        linarith [hOldOrd.1]
      · have h := (abs_lt.mp hclose).2
        linarith [hOldOrd.2.1, hOldOrd.2.2, hOldSideWidth]
    exact ⟨hOldDomain, hclose⟩

/-- Every selected chart state is continued, by a selected chart state at the planned later
request whose test carries the chart rooms, to every later request, keeping the retained collars
beyond the old start and the requested collar window.
Source: 03-separation.tex:106–112,147–148,159–172,203–204,1211–1287; 04-calculus.tex:34–77. -/
theorem suppliedState_continue_retained (X : FrameDispersal E)
    (s : PacketPathState X.core) (hs : SuppliedState X s) (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension s.request R') :
    ∃ s', SuppliedState X s' ∧ PathContinuation s R' s' ∧ s'.request = (X.plan R').working ∧
      ChartTestRooms E (s'.family.test ()) := by
  obtain ⟨s', hs', hcont, hreq, hrooms, -⟩ := suppliedState_continue_retained_ready X s hs R' hr
  exact ⟨s', hs', hcont, hreq, hrooms⟩

end Hilbert16.RawPackets.FramePathSupply
