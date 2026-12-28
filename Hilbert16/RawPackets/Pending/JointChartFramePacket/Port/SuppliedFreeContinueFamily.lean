import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftVertical
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.Pending.BandCompatibleConst
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartFamilyEvaluation
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartPathDerivBound
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
import Hilbert16.OneRateLayers.PathSupply.Pending.LateOrdinaryTest
import Hilbert16.OneRateLayers.PathSupply.Pending.PathThreshold
import Hilbert16.OneRateLayers.PathSupply.Pending.SingleTestFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.UniformReady
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedTestStartRestriction
import Hilbert16.OneRateLayers.PathSupply.RetainedContours
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ChartRawCoveredRestriction
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ContinueAllShiftsGeometry
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FamilyStarts
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.JointGood
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Members
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Seeds
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedStateContinueRetained
/-! # Chart path supply in a chart frame: `SuppliedFreeContinueFamily`

The declarations of the chart path supply that read a chart dispersal, for a dispersal in a
chart frame (`FrameDispersal`). Source: `02-flags.tex:288–774`; `03-separation.tex:78–112`. -/

noncomputable section

namespace Hilbert16.RawPackets.FrameDispersal
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets
open Hilbert16.RawPackets.FramePathSupply
open private chartPathControlFrom_of_same exists_memberGeometry suppliedTest_of_heq uniform_large from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily

open Set Filter Hilbert16.Blueprint Hilbert16.RawPackets.FramePathSupply
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

open Hilbert16.FlagContours in
/-- Every member of a selected family of an availability of chart states with rooms is a selected
chart test with the chart rooms. -/
private theorem member_supplied (X : FrameDispersal E)
    {V : PacketAvailability X.core X.plan} (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V 2 R) (q : ℕ) :
    SuppliedTest E (S.family.test q) (S.evaluation q).lift ∧ ChartTestRooms E (S.family.test q) := by
  obtain ⟨⟨⟨⟨-, hST⟩, -⟩, -⟩, hrooms⟩ := hV (S.history q)
  rw [S.lifts q] at hST
  exact suppliedTest_of_heq (S.request q) (S.tests q) ⟨hST, hrooms⟩

open Hilbert16.FlagContours in
/-- The construction behind `suppliedFree_continueFamily_ready`. -/
private theorem continueFamily_core (X : FrameDispersal E)
    (V : PacketAvailability X.core X.plan) (hV : ∀ h, JointGood X (V.state h))
    (hall : ∀ s, JointGood X s → ∃ h, V.state h = s)
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V 2 R)
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hkeep : (X.plan R').working.ordinary = R'.ordinary)
    (hstarts : ChartFamilyStarts E S.family.test) :
    ∃ minShift : ℝ, 0 ≤ minShift ∧ (X.plan R').working.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V 2 (X.plan R').working,
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ ChartFamilyStarts E S'.family.test := by
  classical
  have hmem := member_supplied X (fun h => (hV h).1) S
  obtain ⟨baseShift, hbase0, hbaseBack, Tall, hTT, hpath, hvalue, hanchor, hstart,
      hrooms, hlog, hcontext, hepsilon, hretained, hrate, hcontrols, hphase, hstartsTall⟩ :=
    exists_continueAllShifts_geometry X S hmem R' hext hval hkeep hstarts
  obtain ⟨Hc, hHc_cmp, hHc⟩ := X.family_coverage R' Tall hrooms
  obtain ⟨Hm, hHm_cmp, hHm⟩ := X.member_cover R' _ Tall hrooms
  have hHccf : Hc.ClockFree := fun e he => by
    rcases hHc_cmp e he with ⟨j, hj⟩ | ⟨i, j, -, hj⟩ <;> rw [hj] <;>
      simp [RateExpression.ClockFree]
  have hHcex : ∀ e ∈ Hc.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases hHc_cmp e he with ⟨j, hj⟩ | ⟨i, j, hij, hj⟩
    · obtain ⟨t, ht, hte⟩ := S.family.logarithm_comparisons j
      exact ⟨t, ht, hj.trans hte.symm⟩
    · obtain ⟨t, ht, hte⟩ := S.family.gap_comparisons i j hij
      exact ⟨t, ht, hj.trans hte.symm⟩
  obtain ⟨Ucc, hUcc⟩ := ControlledPacketTests.exists_uniformReady S.family S.forward Hc hHccf hHcex
  have hHmcf : Hm.ClockFree := fun e he => by
    rcases hHm_cmp e he with ⟨j, hj⟩ | ⟨i, j, -, hj⟩ <;> rw [hj] <;>
      simp [RateExpression.ClockFree]
  have hHmex : ∀ e ∈ Hm.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases hHm_cmp e he with ⟨j, hj⟩ | ⟨i, j, hij, hj⟩
    · obtain ⟨t, ht, hte⟩ := S.family.logarithm_comparisons j
      exact ⟨t, ht, hj.trans hte.symm⟩
    · obtain ⟨t, ht, hte⟩ := S.family.gap_comparisons i j hij
      exact ⟨t, ht, hj.trans hte.symm⟩
  obtain ⟨Ucm, hUcm⟩ := ControlledPacketTests.exists_uniformReady S.family S.forward Hm hHmcf hHmex
  let ms := max (baseShift + 3)
    (max Ucc Ucm + S.family.anchorFloor + (X.plan R').working.backstep + 5)
  have hmsBase : baseShift + 3 ≤ ms := le_max_left _ _
  have hmsTime : max Ucc Ucm + S.family.anchorFloor +
      (X.plan R').working.backstep + 5 ≤ ms := le_max_right _ _
  refine ⟨ms, by linarith, by linarith, fun shift hshift => ?_⟩
  let si : {s : ℝ // baseShift ≤ s} := ⟨shift, by linarith⟩
  let Tf := Tall.reindex (fun q : ℕ => (si, q))
  have hp : ∀ q, (Tf.test q).path = (S.family.test q).path := fun q => hpath (si, q)
  have hv : ∀ q, (Tf.test q).ordinary.value = (S.family.test q).ordinary.value :=
    fun q => hvalue (si, q)
  have ha : ∀ q, (Tf.test q).workingAnchor = (S.family.test q).workingAnchor + shift :=
    fun q => hanchor (si, q)
  have hs : ∀ q, (Tf.test q).geometry.commonStart =
      (S.family.test q).workingAnchor + shift - (X.plan R').working.backstep :=
    fun q => hstart (si, q)
  have hr : ∀ q, ChartTestRooms E (Tf.test q) := fun q => hrooms (si, q)
  have hl : ∀ q sign j z, z ∈ ((Tf.test q).geometry.room sign j).domain →
      ChartLogRegion (Tf.test q).path j z := fun q => hlog (si, q)
  have hc : ∀ q, ∃ Cx : ChartPathContext E (Tf.test q).path (Tf.test q).ordinary.value,
      ∀ sign j, (Tf.test q).geometry.determination sign j =
        chartDetermination E (Tf.test q).path (Tf.test q).ordinary.value
          Cx.region Cx.region_open Cx.analytic := fun q => hcontext (si, q)
  choose Cx hdet using hc
  have hfar : ∀ q sign j z, z ∈ ((Tf.test q).geometry.room sign j).domain →
      (S.family.test q).workingAnchor - R.backstep ≤ z.re ∧
        max Ucc Ucm ≤ z.re := by
    intro q sign j z hz
    have hzstart := hz.1
    rw [(Tf.test q).geometry.common_start sign j, hs q] at hzstart
    have hanch := (S.family.anchor_floor q).trans (S.family.test q).working_anchor_after_tuning
    constructor <;> linarith
  have hready : ∀ q sign j z, z ∈ ((Tf.test q).geometry.room sign j).domain →
      Hc.Ready (Tf.test q).path z.re := by
    intro q sign j z hz
    rw [hp q]
    obtain ⟨h1, h2⟩ := hfar q sign j z hz
    exact hUcc q z.re h1 ((le_max_left _ _).trans h2)
  have hready_m : ∀ q sign j z, z ∈ ((Tf.test q).geometry.room sign j).domain →
      Hm.Ready (Tf.test q).path z.re := by
    intro q sign j z hz
    rw [hp q]
    obtain ⟨h1, h2⟩ := hfar q sign j z hz
    exact hUcm q z.re h1 ((le_max_right _ _).trans h2)
  have hEv : ∀ q, ∃ Ev : PacketEvaluation X.core (Tf.test q),
      Ev.lift = (fun _ j => flagBandLift (Tf.test q).path j) ∧
        ChartFrameBackgroundEvaluation E X.regular Ev := fun q =>
    X.chart_evaluation (X.ordinary_chart R') (Tf.test q) (Cx q).region_open
      (Cx q).analytic (Cx q).smallest_free (hdet q) (hl q) Hc (hHc (si, q)) (hready q)
  choose Ev hEvl hEvc using hEv
  have hmready : ∀ q, MemberReady X (Tf.test q) := fun q =>
    ⟨hl q, fun c => ⟨Hm, hHm c (si, q), hready_m q⟩⟩
  have hST : ∀ q, SuppliedTest E (Tf.test q) (Ev q).lift := by
    intro q
    rw [hEvl q]
    exact ⟨rfl, hepsilon (si, q), Cx q, hdet q⟩
  have hcovTf : Tf.Covers (X.plan R').comparisons := by
    intro e he
    rw [X.plan_comparisons R'] at he
    cases he
  obtain ⟨Ev', ⟨B⟩, hEv'l, hEv'c⟩ := X.chart_bounds R' ℕ Tf hcovTf hr Ev hEvc
  have hmemberS : ∀ q, JointGood X (chartMemberState Tf Ev' B q) := by
    intro q
    refine ⟨⟨⟨⟨⟨hEv'c q, ?_⟩, ?_⟩, R', rfl⟩, ?_⟩, hmready q⟩
    · change SuppliedTest E (Tf.test q) (Ev' q).lift
      rw [hEv'l q]
      exact hST q
    · change FollowsFreeRules (Tf.test q).path
      exact Tf.free_rules q
    · change ChartTestRooms E (Tf.test q)
      exact hr q
  choose hist hhist using fun q => hall _ (hmemberS q)
  have hthreshold : Tf.threshold.comparisons = S.family.threshold.comparisons ++
      [(RateExpression.sinceAnchor, (0 : ℝ))] := hTT
  have hfwd : Tf.UniformClockFreeThresholds := by
    intro H' hH' hH'e backstep hbs
    have hH'e' : ∀ e ∈ H'.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 := by
      intro e he
      obtain ⟨t, ht, hte⟩ := hH'e e he
      rw [hthreshold] at ht
      rcases List.mem_append.1 ht with ht | ht
      · exact ⟨t, ht, hte⟩
      · have ht' := List.mem_singleton.1 ht
        subst t
        have h := hH' e he
        rw [hte] at h
        simp [RateExpression.ClockFree] at h
    obtain ⟨N₀, hN₀⟩ := S.forward H' hH' hH'e' (backstep - shift) (by linarith)
    refine ⟨N₀, fun q hq u hu => ?_⟩
    rw [hp q]
    rw [ha q] at hu
    exact hN₀ q hq u (by linarith)
  have hclock : ∀ e ∈ Tf.threshold.comparisons,
      e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor := by
    intro e he
    rw [hthreshold] at he
    rcases List.mem_append.1 he with h | h
    · exact S.clock_split e h
    · exact Or.inr (congrArg Prod.fst (List.mem_singleton.1 h))
  have hanch : Tendsto (fun q => (Tf.test q).workingAnchor) atTop atTop := by
    simp_rw [ha]
    exact tendsto_atTop_add_const_right atTop shift S.anchors_far
  let S' : SelectedHistoryFamily V 2 (X.plan R').working :=
    { family := Tf
      evaluation := Ev'
      bounds := B
      history := hist
      request := fun q => by rw [hhist q]; rfl
      tests := fun q => by rw [hhist q]; exact HEq.rfl
      lifts := fun q => by rw [hhist q]; rfl
      forward := hfwd
      clock_split := hclock
      controls := Classical.choice (hcontrols si)
      anchors_far := hanch
      rate := fun q => hrate (si, q) }
  have hlift' : ∀ q, (S'.evaluation q).lift = (S.evaluation q).lift := fun q => by
    change (Ev' q).lift = _
    rw [hEv'l q, hEvl q, hp q, (hmem q).1.1]
  refine ⟨S', fun q => ⟨_, hhist q⟩, ?_, ?_, ?_, ?_, hphase si, ?_⟩
  · refine Filter.Eventually.of_forall fun q => ?_
    change (Tf.test q).workingAnchor - (X.plan R').working.backstep - 2 ≤
      (Tf.test q).geometry.commonStart
    rw [ha q, hs q]
    linarith
  · intro q
    refine ⟨?_, ha q, hlift' q, hretained (si, q)⟩
    change SamePacketPath (S.family.test q) (Tf.test q)
    refine ⟨?_, ?_, ?_, ?_, ?_, (hv q).symm⟩ <;> rw [hp q]
  · intro e he
    refine ⟨e, ?_, rfl⟩
    change e ∈ Tf.threshold.comparisons
    rw [hthreshold]
    exact List.mem_append_left _ he
  · refine ⟨(RateExpression.sinceAnchor, (0 : ℝ)), ?_, rfl⟩
    change _ ∈ Tf.threshold.comparisons
    rw [hthreshold]
    exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  · exact hstartsTall.reindex (fun q => (si, q))

/- Proof sketch (`V` has exactly the selected chart states at planned requests with explicit
free-node paths and chart rooms, `PlannedFreeStateWithRooms X`, as states).
`R` is planned: the state of the history `S.history 0` lies at `R` (`S.request 0`) and is a
`PlannedFreeStateWithRooms`, so `R = (X.plan R₀).working`. Write `R'' := (X.plan R').working`: it
refines `R'` (`(X.plan R').refines`), extends `R` (`X.plan_later`), keeps the joins
(`X.plan_joins`) and the collar window (`(X.plan R').collar_window`), and has the room of `R'`
(`hkeep`); it is fixed before the shift.
Members. Continue each member state to `R'` on its path (`suppliedState_continue_retained`,
`continuationClosed_with_freeRules`): the continued state lies at `R''`, on the same path, with the
same lifts, the retained `ε` and good contours, and its test carries the chart rooms
`ChartTestRooms E`. The old ordinary tests take their values in `R''.ordinary.larger` on the rooms
(`hval` and `hkeep`), so no member waits for a return to a smaller room. Reanchor the member tests
at `a_q + shift` (`PacketTest.reanchor` keeps the path), restrict the geometries to begin at
`max (old start) (a_q + shift − R''.backstep − 2)` (`StartFloor`; every backstep clause of the
moved member holds for every `q`, because `a_q − R.backstep ≤ a_q + shift − R''.backstep` by
`R''.backstep ≤ R.backstep + minShift ≤ R.backstep + shift`, and the old member satisfies them at
`R`; beyond the old start the retained collars are the old ones, as
`CompatiblePacketEnlargement.collars`), and list the clock `sinceAnchor` in the threshold (it
diverges on every path, and listing an expression keeps every bound and gating; the other
expressions are the old family's, so `clock_split` holds and the expressions are kept).
Reanchoring and a later start keep the chart rooms (every clause of `ChartTestRooms` is read on the
room domains or beyond the room starts; the room functions, powers and determinations are
unchanged).
Later rooms inside the old rooms. Domains are only narrowed (03-separation.tex:93–94; an inward side
keeps the later rooms as subsets, 03-separation.tex:413–433, `Separation/InwardNarrowing.lean`):
beyond the old start, the later room of a member is the room of its later contours (built on the
old determination `(S.family.test q).geometry.determination`, with the retained good contours and
the collar widths cut to the old ones) cut by the old room's lower and upper boundaries. A larger
side weight moves the side inward (`BandDetermination.barrier`, `side_equation`), and a smaller
margin at a join that is not retained moves its good contour up towards the side
(`good_equation`: `cos (Im L_j) = ε_j / Λ_j` with the phase in `(0, π/2)`), so the cut room is
ordered. Hence the ordinary values on the later rooms lie in `R''.ordinary.larger` (`hval`,
`hkeep`), the later rooms lie in the old ordinary strips (`ordinary_room_width` at `R`), and in the
angular ranges of the order-`N` path estimates below (`ContourConstruction.broad_range`).
Later ordinary tests. The later ordinary test of a member is its old one, read at order
`R''.jetOrder` and cut to start at `s_q := a_q + shift − R''.backstep − 3` (domain cut by
`s_q < re`; same value and half width). Every real `u > s_q` lies in the domain of the order-`N`
ordinary witness of `hstarts N` at `S₀ := u − 2` (it starts in `[u − 2, u − 1]`, and its real
reference agrees with the old one near `u`), so the real jets of positive order `≤ N` at `u` are
at most the common `jetModulus`; order `0` and the positive orders `≤ R.jetOrder` keep the old
family's common bounds. With `s_q` beyond a point `U₀` after which `jetModulus ≤ 1`, these give the
common jet bound and small-jet modulus of the later family; the slow jets of order `R''.jetOrder`
follow from `jetModulus → 0`. The start `s_q` lies after the old start, before the later rooms
(they begin at or after `a_q + shift − R''.backstep − 2`) and at `a_q + shift − R''.backstep − 3`
(`backstep_room`).
Family. Family bounds by `X.chart_bounds R'` on the whole ℕ-family with these chart rooms; the member
states are the `chartMemberState`s of it (Exact; planned at `R''`); the clock-free thresholds are
ready from `a_q + shift − R''.backstep` on a tail by the uniform path estimates (as for the seed
family: `standardKind_diverges` and the path estimates on forward rays); common controls; rate
constant `2` as for the seed family.
Horizontal phase. The chart logarithms are complex analytic on the chart domain
(`chartLogIterate_analyticAt`, Pending/ChartLogSmooth.lean), so `∂_u Im L_j = −∂_v Re L_j` on the
later rooms. These lie in the angular ranges of the order-`N` path estimates `H_q` of `hstarts N`,
whose constant, polylog power and error are at most the common `C`, `p` and `error`; so
`vertical_real_speed`, `positive` and `first_bounds` give
`|∂_u Im L_j| ≤ Λ_j ≤ C f_j (1 + log f_j)^p ≤ exp ((C 2^p + p + 1) f_j)` beyond the point where the
common error is below one: the computation of `PathEstimatesBase.horizontal_phase_of_logarithm_defect`
(Blueprint/Pending/PathHorizontalOfDefect.lean) with zero defect and the common constants. This is
`UniformHorizontalPhase S'.family` (02-flags.tex:352–364,389–407).
Common shift threshold. The later order is `N := R''.jetOrder + R''.taylorOrder`. `hstarts N` gives
a control order `J ≥ N + 2`, an offset `M ≥ 0`, a width and common constants such that every member
has the order-`N` path estimates, the order-`J` chart backgrounds and an order-`N` ordinary test
starting within one unit after `S₀`, from every start `S₀ ≥ a_q + M` (`ChartPathControlFrom`).
Continue the members with these controls in place of the per-member choices of
`suppliedState_continue_retained` (`Cx.estimates`, `Cx.backgrounds`, `Cx.ordinary` at `N`): the
contours (`flag_retained_contours_of_compatible`), the chart cut and the chart log region are built
from the common constants, so their starts and the readiness of the coverage threshold
`X.coverage R'` (read at those constants) lie below `a_q + M'` for one `M' ≥ M` for all `q`. Let `A`
be the family's anchor floor (`anchor_floor`; working anchors lie after path anchors). Take for
`minShift` the maximum of `0`, `R''.backstep − R.backstep + 3`, `M' + R''.backstep + 5` and
`U₀ + A + R''.backstep + 3`; then for `shift ≥ minShift` every member's new floor
`a_q + shift − R''.backstep − 2` is past all of them, and `s_q ≥ max (a_q + M + 2) U₀` lies after
the old ordinary start. The return to a smaller ordinary neighbourhood is not needed (`hval`,
`hkeep`) and stays individual (03-separation.tex:106–112).
Certificate of the successor family. Its members are on the same paths with later starts and the
same ordinary functions, their working anchors are `a_q + shift ≥ a_q`, and their chart contexts are
the retained ones; so for every order the witnesses of `hstarts` serve `S'` with the same offset.
Source: 02-flags.tex:288–336,352–364; 03-separation.tex:91–112,1131–1166,1211–1299;
04-calculus.tex:46–77. -/
/-- A controlled family of selected chart states whose members have the later-order chart controls
from common starts continues to the plan of a later request whose room contains the family's
ordinary values and is kept by that plan: with one common shift threshold, and then for every larger
common shift of the working anchors, by an exact family on the same paths whose geometries start at
the moved floor, which keeps the old threshold expressions, lists the anchor clock, has one
horizontal phase bound and again has the later-order chart controls from common starts, at the rate
constant `2`.
Source: 02-flags.tex:288–336,352–407; 03-separation.tex:91–112,1131–1166,1211–1299. -/
theorem suppliedFree_continueFamily_ready (X : FrameDispersal E)
    (V : PacketAvailability X.core X.plan) (hV : ∀ h, JointGood X (V.state h))
    (hall : ∀ s, JointGood X s → ∃ h, V.state h = s)
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V 2 R)
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hkeep : (X.plan R').working.ordinary = R'.ordinary)
    (hstarts : ChartFamilyStarts E S.family.test) :
    ∃ minShift : ℝ, 0 ≤ minShift ∧ (X.plan R').working.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V 2 (X.plan R').working,
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ ChartFamilyStarts E S'.family.test :=
  continueFamily_core X V hV hall S R' hext hval hkeep hstarts

end Hilbert16.RawPackets.FrameDispersal
