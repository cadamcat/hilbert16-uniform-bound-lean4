import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberMembersUpgrade
import Hilbert16.CleanRoom.Calculus.NumberUniformTransport
import Hilbert16.CleanRoom.Calculus.TerminalGrowthGeometryClock
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.Pending.UniformMemberUpgrade
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.ChildTransport
import Hilbert16.ZeroTargets.SelectedTest
/-! # Transport of a preceding-fringe estimate on selected working windows
Source: `03-separation.tex:91–112,901–907,1243–1256,1336–1392`;
`04-calculus.tex:40–43,59–68`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

open Hilbert16.PackageProofs.FirstLeafTargetFamilies
open private samePacketPath_of_heq_family transportNarrowing transportNarrowing_room
  transportNarrowing_epsilon transportNarrowing_error transportNarrowing_constant transportNarrowing_sideWeight
  transportNarrowing_polylogPower transportNarrowing_bufferPower
  from Hilbert16.Separation.Pending.UniformMemberUpgrade
open private commonStart_of_contour from Hilbert16.CleanRoom.Calculus.NumberMembersUpgrade

/-- A common transition estimate. The family supplies the fixed lead
from its own working anchor at which the member estimates are ready. -/
structure WorkingChildUpgrade {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (c : ℝ) where
  upgrade : ∀ q, EarlierChildUpgrade (P.member q) c
  constant : ℝ
  constant_bound : ∀ q, (upgrade q).constant ≤ constant
  precision : ℝ
  precision_positive : 0 < precision
  precision_bound : ∀ q, precision ≤ (upgrade q).precision
  epsilon : ℝ
  epsilon_positive : 0 < epsilon
  epsilon_bound : ∀ q, epsilon ≤ (upgrade q).selected.geometry.epsilon p
  /-- Below `p` the selected geometries keep the members' collar parameters (`inner_epsilon` of the
  narrowing, retained joins of the contour state), so one lower bound serves every band `i ≤ p`. -/
  epsilon_inner : ∀ q (i : Fin m), i < p → epsilon ≤ (upgrade q).selected.geometry.epsilon i
  far : RateThreshold m
  far_gate : familyGate P.source.family far
  lead : ℝ
  lead_nonneg : 0 ≤ lead
  far_ready : ∀ q u, (P.source.family.test q).workingAnchor + lead ≤ u →
    far.Ready (P.source.family.test q).path u →
    (upgrade q).far.threshold.Ready (P.member q).test.path u
  contourRequest : PacketRequest m n k b
  contour : ControlledPacketTests F b contourRequest ℕ
  contour_request : ∀ q, (D.pathSupply.state (upgrade q).contourHistory).request = contourRequest
  contour_test : ∀ q,
    HEq ((D.pathSupply.state (upgrade q).contourHistory).family.test ()) (contour.test q)
  selectedError : VanishingModulus
  selected_error : ∀ q u, (upgrade q).selected.geometry.commonStart < u →
    (upgrade q).selected.geometry.error.value u ≤ selectedError.value u
  selectedBound : ℝ
  selected_bound : ∀ q, (upgrade q).selected.geometry.constant ≤ selectedBound
  selected_weight : ∀ q, (upgrade q).selected.geometry.sideWeight ≤ selectedBound
  selectedPolylog : ℕ
  selected_polylog : ∀ q, (upgrade q).selected.geometry.polylogPower ≤ selectedPolylog
  selectedBuffer : ℕ
  selected_buffer : ∀ q, (upgrade q).selected.geometry.bufferPower ≤ selectedBuffer

/-- Every earlier child of `a` is upgraded along the family with common constants.
Source: 03-separation.tex:1080–1092,1240–1256,1336–1427. -/
abbrev WorkingEarlierUpgrades {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) :=
  ∀ c ∈ earlierChildSet C p ell a, WorkingChildUpgrade P c

/-- The member-wise earlier upgrades of a uniform family of upgrades. -/
def WorkingEarlierUpgrades.upgrades {D : PacketData C} {p : Fin m} {ell : Space m}
    {P : TerminalWorkingPrefix D p ell} {a : ℝ} (U : WorkingEarlierUpgrades P a) (q : ℕ) :
    EarlierChildrenUpgraded (P.member q) a :=
  fun c hc => (U c hc).upgrade q

theorem exists_uniform_upgrade_far_atWorkingCut
    (P : TerminalWorkingPrefix D p ell) {c : ℝ} (hp : p.val + 1 < m)
    (P' : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (same : ∀ q, SamePacketPath (P.source.family.test q) (P'.source.family.test q))
    (listed : ∃ t ∈ P.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (memberPath : ∀ q, SamePacketPath (P.source.family.test q) (P.member q).test)
    (B : CoupledProxyFamily P'.coupling.coupled)
    (upgrade : PrecedingTransitionUpgrade P'.coupling.coupled B)
    {K : ℝ}
    (clock : ClockValuesAtMost (⟨B.far.threshold.comparisons ++ upgrade.far.threshold.comparisons⟩ :
      RateThreshold m) K)
    {vOld : ℝ} (parentClock : ClockValuesAtMost P.coupling.control.far.threshold vOld) :
    ∃ (far : RateThreshold m) (X : ℕ → ℝ), familyGate P.source.family far ∧
      ClockValuesAtMost far (max vOld (K + 4)) ∧
      (∀ q, (B.narrowing q).geometry.commonStart ≤ X q) ∧
      (∀ q, (P'.source.family.test q).workingAnchor + upgrade.anchorMargin ≤ X q) ∧
      (∀ q u, X q ≤ u → upgrade.far.threshold.Ready (P'.source.family.test q).path u) ∧
      ∀ q u, (P'.source.family.test q).workingAnchor + upgrade.anchorMargin + 4 ≤ u →
        far.Ready (P.source.family.test q).path u →
        (P.member q).test.path.start < u ∧ X q + 1 ≤ u ∧
          (P.member q).control.far.threshold.Ready (P.member q).test.path u := by
  let H : RateThreshold m := ⟨B.far.threshold.comparisons ++ upgrade.far.threshold.comparisons⟩
  have gateH : familyGate P'.source.family H := gate_append B.far.expressions upgrade.far.expressions
  obtain ⟨T, forward⟩ := P'.coupling.control.forward_ready (Nat.succ_pos p.val) H gateH
  let left (q : ℕ) := clockReach (P'.source.family.test q).path H
    (max T ((P'.source.family.test q).workingAnchor + upgrade.anchorMargin))
  let X (q : ℕ) := left q + 2
  have base (q : ℕ) : max T ((P'.source.family.test q).workingAnchor + upgrade.anchorMargin) ≤ left q :=
    base_le_clockReach _ _ _
  have ray (q : ℕ) (u : ℝ) (hu : left q ≤ u) : H.Ready (P'.source.family.test q).path u := by
    have working := (P'.source.family.test q).commonStart_lt_workingAnchor
    have start := (le_max_right T _).trans ((base q).trans hu)
    refine forward q u (by linarith [upgrade.anchorMargin_nonnegative]) ((le_max_left _ _).trans
      ((base q).trans hu)) (fun e he hc => (clock_le_clockReach _ he hc).trans hu)
  have narrow (q : ℕ) : (B.narrowing q).geometry.commonStart ≤ X q := by
    have common := (P'.source.family.test q).commonStart_lt_workingAnchor
    have start := (le_max_right T _).trans (base q)
    have hreal := B.full_forward q (left q + 1) (by linarith [upgrade.anchorMargin_nonnegative])
      (fun u hu => (ready_append.mp (ray q u (by linarith))).1) (X q) (by dsimp [X]; linarith)
    exact ((real_mem_fullCoupledDomain_iff _ _ _).mp hreal).le
  let positions := farAt p H T 4
  let far : RateThreshold m :=
    ⟨P.coupling.control.far.threshold.comparisons ++ positions.comparisons⟩
  have positionType (e : RateExpression m × ℝ) (he : e ∈ positions.comparisons) :
      (e.1 = .sinceAnchor ∧ e.2 ≤ K + 4) ∨ e.1 = .logarithm (smallestBand p) := by
    rcases List.mem_append.mp he with hclock | hposition
    · obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hclock
      obtain ⟨hH, hkind⟩ := List.mem_filter.mp hentry
      have hclock := isClock_eq hkind
      have hvalue : entry.2 ≤ K := clock entry hH hclock
      exact Or.inl ⟨hclock, add_le_add hvalue le_rfl⟩
    · rw [List.mem_singleton] at hposition
      exact Or.inr (congrArg Prod.fst hposition)
  obtain ⟨clockExpr, clockMem, clockEq⟩ := listed
  have gatePositions : familyGate P.source.family positions := by
    intro e he
    rcases positionType e he with ⟨hc, -⟩ | hlog
    · exact ⟨clockExpr, clockMem, hc.trans clockEq.symm⟩
    · obtain ⟨t, ht, kind⟩ := P.source.family.logarithm_comparisons (smallestBand p)
      exact ⟨t, ht, hlog.trans kind.symm⟩
  have gate : familyGate P.source.family far := by
    intro e he
    exact (List.mem_append.mp he).elim (P.coupling.control.far.expressions e) (gatePositions e)
  have clockBound : ClockValuesAtMost far (max vOld (K + 4)) := by
    intro e he hc
    rcases List.mem_append.mp he with member | position
    · exact (parentClock e member hc).trans (le_max_left _ _)
    · rcases positionType e position with ⟨_, bound⟩ | bad
      · exact bound.trans (le_max_right _ _)
      · rw [hc] at bad
        cases bad
  refine ⟨far, X, gate, clockBound, narrow, fun q => ?_, fun q u hu => ?_, ?_⟩
  · have hbase := (le_max_right T _).trans (base q)
    dsimp [X]
    linarith
  · have h := ray q u (by dsimp [X] at hu; linarith)
    exact (ready_append.mp h).2
  · intro q u lead ready
    obtain ⟨hbase, hpos⟩ := (ready_append (H₁ := P.coupling.control.far.threshold)
      (H₂ := positions)).mp ready
    have hworking : (P.source.family.test q).path.anchor < u := by
      have h := (P'.source.family.test q).working_anchor_after_tuning
      rw [← (same q).2.2.2.2.1] at h
      linarith [upgrade.anchorMargin_nonnegative]
    have hparentStart : (P.member q).test.path.start < u := by
      have ha := (P.member q).test.path.anchor_after_start
      rw [← (memberPath q).2.2.2.2.1] at ha
      exact ha.trans hworking
    have hdpos : positions.Ready (P'.source.family.test q).path u :=
      RateThreshold.ready_congr (same q).2.1 (same q).2.2.2.2.1 hpos
    have hdonorAnchor : (P'.source.family.test q).path.anchor < u := by
      rwa [← (same q).2.2.2.2.1]
    have hdonorStart := (P'.source.family.test q).path.anchor_after_start.trans hdonorAnchor
    have hfar := farAt_ready hdpos hdonorStart
    have hleft : left q < u - 3 := by
      refine clockReach_lt (max_lt (by linarith [hfar.1]) ?_) (fun e he hc => ?_)
      · linarith
      · linarith [hfar.2 e he hc]
    have memberReady : (P.member q).control.far.threshold.Ready (P.member q).test.path u := by
      rw [P.coupling.far q]
      exact RateThreshold.ready_congr (memberPath q).2.1 (memberPath q).2.2.2.2.1 hbase
    exact ⟨hparentStart, by dsimp [X]; linarith, memberReady⟩

theorem working_member_transport_far {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) {c : ℝ} (hp : p.val + 1 < m)
    (P' : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (B : CoupledProxyFamily P'.coupling.coupled)
    (upgrade : PrecedingTransitionUpgrade P'.coupling.coupled B) (q : ℕ)
    (hsame : SamePacketPath (P.member q).test (P'.source.family.test q))
    (X : ℝ) (hXstart : (B.narrowing q).geometry.commonStart ≤ X)
    (hXanchor : (P'.source.family.test q).workingAnchor + upgrade.anchorMargin ≤ X)
    (hXready : ∀ u, X ≤ u → upgrade.far.threshold.Ready (P'.source.family.test q).path u) :
    ∃ far : CoupledFarThreshold (P.member q).coupled,
      (∀ u, (P.member q).test.path.start < u → X + 1 ≤ u →
        (P.member q).control.far.threshold.Ready (P.member q).test.path u →
          far.threshold.Ready (P.member q).test.path u) ∧
      (∀ u, (P.member q).test.path.start < u → far.threshold.Ready (P.member q).test.path u →
        ∀ sign j, ((B.narrowing q).geometry.room sign j).start < u) ∧
      (∀ u, (B.narrowing q).geometry.commonStart < u →
        far.threshold.Ready (P.member q).test.path u →
          (P'.source.family.test q).workingAnchor + upgrade.anchorMargin ≤ u ∧
            upgrade.far.threshold.Ready (P'.source.family.test q).path u) := by
  let extra : RateExpression m × ℝ :=
    (.logarithm (P.member q).test.path.smallestNode, Real.exp (X + 1))
  let far : CoupledFarThreshold (P.member q).coupled := {
    threshold := ⟨(P.member q).control.far.threshold.comparisons ++ [extra]⟩
    expressions := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact (P.member q).control.far.expressions e he
      · have heExtra : e = extra := by simpa using he
        subst e
        obtain ⟨t, ht, hte⟩ := (P.member q).family.logarithm_comparisons
          (P.member q).test.path.smallestNode
        exact ⟨t, ht, by simpa [extra] using hte.symm⟩
    packet_ready := by
      intro i u hready
      exact (P.member q).control.far.packet_ready i u
        (fun e he => hready e (List.mem_append.mpr (Or.inl he)))
  }
  have hExtra : ∀ u, far.threshold.Ready (P.member q).test.path u →
      Real.exp (X + 1) ≤
        (P.member q).test.path.referenceLog (P.member q).test.path.smallestNode u := by
    intro u hready
    have h := hready extra (by simp [far, extra])
    simpa [far, extra, RateExpression.eval] using h
  refine ⟨far, ?_, ?_, ?_⟩
  · intro u hstart hX hready e he
    rcases List.mem_append.mp he with he | he
    · exact hready e he
    · have heExtra : e = extra := by simpa using he
      subst e
      have hlog := (P.member q).test.path.smallest_log u hstart
      have hexp : Real.exp (X + 1) ≤ Real.exp u := Real.exp_le_exp.mpr hX
      simpa [extra, RateExpression.eval, hlog] using hexp
  · intro u hstart hready sign j
    have hforce := hExtra u hready
    rw [(P.member q).test.path.smallest_log u hstart] at hforce
    have hXu : X < u := by
      have hle : X + 1 ≤ u := Real.exp_le_exp.mp hforce
      linarith
    rw [((B.narrowing q).geometry).common_start sign j]
    exact lt_of_le_of_lt hXstart hXu
  · intro u hu hready
    have hNextStart : (P'.source.family.test q).path.start < u :=
      lt_of_le_of_lt ((B.narrowing q).geometry).path_start hu
    have hSmallest : (P.member q).test.path.smallestNode =
        (P'.source.family.test q).path.smallestNode := by
      apply Fin.ext
      have hG := (P.member q).test.path.smallest_last
      have hNext := (P'.source.family.test q).path.smallest_last
      omega
    obtain ⟨_, hReference, _, _, _, _⟩ := hsame
    have hReferenceValue :
        (P.member q).test.path.referenceLog (P.member q).test.path.smallestNode u
          = Real.exp u := by
      rw [hSmallest, hReference]
      exact (P'.source.family.test q).path.smallest_log u hNextStart
    have hforce := hExtra u hready
    rw [hReferenceValue] at hforce
    have hXu : X < u := by
      have hle : X + 1 ≤ u := Real.exp_le_exp.mp hforce
      linarith
    exact ⟨le_trans hXanchor hXu.le, hXready u hXu.le⟩


private theorem familyNarrowingFringe_mem_precedingTargets {D : PacketData C}
    {p : Fin m} {ell : Space m} {c : ℝ} {hp : p.val + 1 < m}
    (P' : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (B : CoupledProxyFamily P'.coupling.coupled) (q : ℕ) (sign : Bool) (z : ℂ)
    (hfr : z ∈ ((B.narrowing q).geometry.room sign p).fringe)
    (hgt : ((B.narrowing q).geometry.room sign p).good z.re +
      ((B.narrowing q).geometry.room sign p).collarWidth z.re < signedHeight sign z) :
    z ∈ precedingFringeTargets B q sign (Nat.succ_pos p.val) := by
  let child : Fin m := ⟨p.val + 1, hp⟩
  let N := (B.narrowing q).geometry
  have hprev := ZeroTargets.previousLevel_succ_eq p hp (Nat.succ_pos p.val)
  have hfrKeep : z ∈ (N.room sign p).fringe := hfr
  rcases hfr with ⟨hdom, hlow, hside⟩
  have hdom0 : z ∈ ((P'.source.family.test q).geometry.room sign p).domain :=
    (B.narrowing q).domains sign p hdom
  have hstart0 : ((P'.source.family.test q).geometry.room sign p).start < z.re := hdom0.1
  have hjoin := (B.narrowing q).inner_joins sign p z.re (by
    change p.val < p.val + 1
    omega) hdom.1 hstart0
  have hrooms := (B.narrowing q).inner_rooms sign p z.re (by
    change p.val < p.val + 1
    omega) hdom.1 hstart0
  have hlow0 : ((P'.source.family.test q).geometry.room sign p).good z.re -
      ((P'.source.family.test q).geometry.room sign p).collarWidth z.re < signedHeight sign z := by
    rw [← hjoin, ← hrooms.1]
    exact hlow
  have hfr0 : z ∈ ((P'.source.family.test q).geometry.room sign p).fringe := by
    refine ⟨hdom0, hlow0, ?_⟩
    rw [← hrooms.2]
    exact hside
  have hgt0 : ((P'.source.family.test q).geometry.room sign p).good z.re +
      ((P'.source.family.test q).geometry.room sign p).collarWidth z.re < signedHeight sign z := by
    rw [← hjoin, ← hrooms.1]
    exact hgt
  have hnextDom : z ∈ (N.room sign child).domain :=
    N.fringe_overlap sign p hp hfrKeep
  have hcommon : N.commonStart < z.re := by
    rw [← N.common_start sign p]
    exact hdom.1
  have hnest := N.contours_nested sign p hp z.re hcommon
  have hordered := (N.room sign child).ordered z.re hnextDom.1
  have hcollarPos := (N.room sign child).collar_positive z.re hnextDom.1
  have hwidthPos := (N.room sign child).side_positive z.re hnextDom.1
  have hparentWidthPos := (N.room sign p).side_positive z.re hdom.1
  have hnextSide : signedHeight sign z < (N.room sign child).side z.re := by
    rcases hordered with ⟨_, hordered, _⟩
    linarith
  have hcoupled : z ∈ coupledDomain N sign child := by
    change ∃ j : Fin m, j ≤ child ∧ z ∈ (N.room sign j).domain ∧
      (if j < child then signedHeight sign z <
        (N.room sign j).good z.re + (N.room sign j).collarWidth z.re
       else signedHeight sign z < (N.room sign child).side z.re)
    refine ⟨child, le_rfl, hnextDom, ?_⟩
    simpa using hnextSide
  change z ∈ coupledDomain N sign child ∧
    z ∈ ((P'.source.family.test q).geometry.room sign (previousLevel child
      (Nat.succ_pos p.val))).fringe ∧
    ((P'.source.family.test q).geometry.room sign (previousLevel child
      (Nat.succ_pos p.val))).good z.re +
      ((P'.source.family.test q).geometry.room sign (previousLevel child
        (Nat.succ_pos p.val))).collarWidth z.re < signedHeight sign z
  rw [hprev]
  exact ⟨hcoupled, hfr0, hgt0⟩

/-- The preceding fringe lies in the next family evaluation domain. -/
private theorem precedingFringe_mem_familyEvalDomain {D : PacketData C}
    {p : Fin m} {ell : Space m} {c : ℝ} {hp : p.val + 1 < m}
    (P' : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (B : CoupledProxyFamily P'.coupling.coupled) (q : ℕ) (sign : Bool) (w : ℂ)
    (hfr : w ∈ precedingFringeTargets B q sign (Nat.succ_pos p.val))
    (hw : (P'.source.family.test q).InWindow P'.coupling.coupled.bounds.threshold w.re) :
    w ∈ (P'.source.evaluation q).domain sign
      ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
        prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩ := by
  let child : Fin m := ⟨p.val + 1, hp⟩
  have fr := hfr.2.1
  rw [ZeroTargets.previousLevel_succ_eq p hp (Nat.succ_pos p.val)] at fr
  have side := Hilbert16.PackageProofs.SourceEnvelope.coupledDomain_below_outer_side _
    ((B.narrowing q).coupled_subset sign hfr.1)
  exact (P'.coupling.coupled.packet q sign).piece_domain child le_rfl w
    ⟨⟨(P'.source.family.test q).geometry.fringe_overlap sign p hp fr, side.le⟩, hw⟩
    (fun h => absurd h (lt_irrefl _))

set_option maxHeartbeats 1000000 in
theorem working_member_upgrade_on_path {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (P' : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (path : ∀ q, SamePacketPath (P.member q).test (P'.source.family.test q))
    (lifts : ∀ q, (P'.source.evaluation q).lift = ((P.member q).evaluation ()).lift)
    (B : CoupledProxyFamily P'.coupling.coupled)
    (upgrade : PrecedingTransitionUpgrade P'.coupling.coupled B)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (q : ℕ) (far : CoupledFarThreshold (P.member q).coupled)
    (hstarts : ∀ u, (P.member q).test.path.start < u →
      far.threshold.Ready (P.member q).test.path u →
        ∀ sign j, ((B.narrowing q).geometry.room sign j).start < u)
    (hready : ∀ u, (B.narrowing q).geometry.commonStart < u →
      far.threshold.Ready (P.member q).test.path u →
        (P'.source.family.test q).workingAnchor + upgrade.anchorMargin ≤ u ∧
          upgrade.far.threshold.Ready (P'.source.family.test q).path u) :
    ∃ U : EarlierChildUpgrade (P.member q) c,
      U.constant = upgrade.constant ∧ U.precision = upgrade.precision ∧ U.far = far ∧
      U.contourHistory = P'.source.history q ∧
      U.selected.geometry.epsilon = (B.narrowing q).geometry.epsilon ∧
      U.selected.geometry.error = (B.narrowing q).geometry.error ∧
      U.selected.geometry.constant = (B.narrowing q).geometry.constant ∧
      U.selected.geometry.sideWeight = (B.narrowing q).geometry.sideWeight ∧
      U.selected.geometry.polylogPower = (B.narrowing q).geometry.polylogPower ∧
      U.selected.geometry.bufferPower = (B.narrowing q).geometry.bufferPower ∧
      U.contourLevel = ⟨p.val + 1, hp⟩ := by
  have hsame_fam := path q
  have hcontour_path : SamePacketPath (P.member q).test
      ((D.pathSupply.state (P'.source.history q)).family.test ()) :=
    samePacketPath_of_heq_family hsame_fam
      (P'.source.request q) (P'.source.tests q)
  let N_selected := transportNarrowing (P'.source.request q) (P'.source.tests q) (B.narrowing q)
  let U : EarlierChildUpgrade (P.member q) c :=
    { zero := zero
      contourHistory := P'.source.history q
      contour_path := hcontour_path
      contour_order := by
        rw [P'.source.request q]
        exact P'.coupling.control.taylor_order (Nat.succ_pos p.val)
      contourLevel := ⟨p.val + 1, hp⟩
      contour_level := Nat.le_succ p.val
      selected := N_selected
      domain := fun sign => {z ∈ precedingFringeTargets B q sign (Nat.succ_pos p.val) |
        (P'.source.family.test q).InWindow P'.coupling.coupled.bounds.threshold z.re}
      raw := fun sign =>
        { lift := ((P'.source.evaluation q).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
              prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩).lift
          jet := ((P'.source.evaluation q).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
              prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩).jet
          locally_represented := by
            intro z hz
            rw [child_label_next_prefix p ell c hp]
            have hdom : ∀ w, w ∈ {z ∈ precedingFringeTargets B q sign (Nat.succ_pos p.val) |
                (P'.source.family.test q).InWindow P'.coupling.coupled.bounds.threshold z.re} →
                w ∈ (P'.source.evaluation q).domain sign
                  ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
                    prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩ := fun w hw =>
              precedingFringe_mem_familyEvalDomain P' B q sign w hw.1 hw.2
            obtain ⟨W, r, hWo, hzW, htag, h⟩ :=
              ((P'.source.evaluation q).raw sign
                ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
                  prefixCoefficients (Function.update ell p c)
                    ⟨p.val + 1, hp⟩⟩).locally_represented z (hdom z hz)
            refine ⟨W, r, hWo, hzW, htag, fun w hw => ?_⟩
            rw [ZeroTargets.samePacketPath_input_eq (P.member q).test (P'.source.family.test q) hsame_fam]
            exact h w ⟨hw.1, hdom w hw.2⟩ }
      lift := fun sign => by
        show ((P'.source.evaluation q).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
              prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩).lift
          = (((P.member q).evaluation ()).raw sign
            (PacketLabel.child p (prefixCoefficients ell p) c)).lift
        rw [child_label_next_prefix p ell c hp]
        have e1 := (P'.source.evaluation q).raw_lift sign (⟨p.val + 1, hp⟩ : Fin m)
          (prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩)
        have e2 := ((P.member q).evaluation ()).raw_lift sign (⟨p.val + 1, hp⟩ : Fin m)
          (prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩)
        have e_lift : (P'.source.evaluation q).lift sign ⟨p.val + 1, hp⟩
            = ((P.member q).evaluation ()).lift sign ⟨p.val + 1, hp⟩ := by
          rw [lifts q]
        rw [e1, e_lift]
        exact e2.symm
      constant := upgrade.constant
      constant_positive := upgrade.constant_positive
      precision := upgrade.precision
      precision_positive := upgrade.precision_positive
      far := far
      selected_ready := fun u hu hfar sign j => by
        rw [transportNarrowing_room (P'.source.request q) (P'.source.tests q)]
        exact hstarts u ((P.member q).test.geometry.path_start.trans_lt hu) hfar sign j
      covers_fringe := fun sign z hfr hgt hfar => by
        rw [transportNarrowing_room (P'.source.request q) (P'.source.tests q)] at hfr hgt
        have hstart : (B.narrowing q).geometry.commonStart < z.re := by
          have h : ((B.narrowing q).geometry.room sign p).start < z.re := hfr.1.1
          rwa [(B.narrowing q).geometry.common_start] at h
        obtain ⟨hanchor, hupg⟩ := hready z.re hstart hfar
        exact ⟨familyNarrowingFringe_mem_precedingTargets P' B q sign z hfr hgt,
          ((sub_le_self _ P'.request.backstep_nonnegative).trans
            (le_add_of_nonneg_right upgrade.anchorMargin_nonnegative)).trans hanchor,
          upgrade.far.packet_ready q z.re hupg⟩
      bound := fun sign z hfr hgt hfar => by
        rw [transportNarrowing_room (P'.source.request q) (P'.source.tests q)] at hfr hgt
        have hmem := familyNarrowingFringe_mem_precedingTargets P' B q sign z hfr hgt
        have hstart : (B.narrowing q).geometry.commonStart < z.re := by
          have h : ((B.narrowing q).geometry.room sign p).start < z.re := hfr.1.1
          rwa [(B.narrowing q).geometry.common_start] at h
        obtain ⟨hanchor, hupg⟩ := hready z.re hstart hfar
        have hb := upgrade.bound q sign (Nat.succ_pos p.val) z hmem hanchor hupg
        rw [ZeroTargets.previousLevel_succ_eq p hp (Nat.succ_pos p.val)] at hb
        rw [← ZeroTargets.samePacketPath_joinCost_eq (P.member q).test (P'.source.family.test q) hsame_fam p z.re] at hb
        exact hb }
  refine ⟨U, rfl, rfl, rfl, rfl,
    transportNarrowing_epsilon _ _,
    transportNarrowing_error _ _,
    transportNarrowing_constant _ _,
    transportNarrowing_sideWeight _ _,
    transportNarrowing_polylogPower _ _,
    transportNarrowing_bufferPower _ _, rfl⟩


theorem working_child_upgrade_of_members_on_far {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) {c : ℝ} (hp : p.val + 1 < m)
    (P' : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (B : CoupledProxyFamily P'.coupling.coupled) (hB : ProxyNarrowingControls B)
    (U : ∀ q, EarlierChildUpgrade (P.member q) c) (K κ : ℝ) (hκ : 0 < κ)
    (hconstant : ∀ q, (U q).constant ≤ K) (hprecision : ∀ q, κ ≤ (U q).precision)
    (hcontour : ∀ q, (U q).contourHistory = P'.source.history q)
    (hepsilon : ∀ q, (U q).selected.geometry.epsilon = (B.narrowing q).geometry.epsilon)
    (herror : ∀ q, (U q).selected.geometry.error = (B.narrowing q).geometry.error)
    (hbound : ∀ q, (U q).selected.geometry.constant = (B.narrowing q).geometry.constant)
    (hweight : ∀ q, (U q).selected.geometry.sideWeight = (B.narrowing q).geometry.sideWeight)
    (hpolylog : ∀ q,
      (U q).selected.geometry.polylogPower = (B.narrowing q).geometry.polylogPower)
    (hbuffer : ∀ q, (U q).selected.geometry.bufferPower = (B.narrowing q).geometry.bufferPower)
    (far : RateThreshold m) (hgate : familyGate P.source.family far)
    (lead : ℝ) (lead0 : 0 ≤ lead)
    (hready : ∀ q u, (P.source.family.test q).workingAnchor + lead ≤ u →
      far.Ready (P.source.family.test q).path u →
      (U q).far.threshold.Ready (P.member q).test.path u) :
    ∃ Uc : WorkingChildUpgrade P c, Uc.precision = κ ∧
      Uc.epsilon = (Finset.Iic p).inf' ⟨p, Finset.mem_Iic.mpr le_rfl⟩ P'.source.geometry.epsilon ∧ (∀ q, Uc.upgrade q = U q) ∧ Uc.far = far ∧ Uc.lead = lead := by
  rcases hB with ⟨e, K', N, Nb, h⟩
  have hp_lt : p < ⟨p.val + 1, hp⟩ := Nat.lt_succ_self p.val
  have hmem : p ∈ Finset.Iic p := Finset.mem_Iic.mpr le_rfl
  have hpos : (0 : ℝ) < (Finset.Iic p).inf' ⟨p, hmem⟩ P'.source.geometry.epsilon :=
    (Finset.lt_inf'_iff ⟨p, hmem⟩).2 fun j _ => P'.source.geometry.epsilon_positive j
  have hle_p (q : ℕ) :
      (Finset.Iic p).inf' ⟨p, hmem⟩ P'.source.geometry.epsilon ≤ (U q).selected.geometry.epsilon p := by
    rw [congr_fun (hepsilon q) p]
    rw [(B.narrowing q).inner_epsilon p hp_lt]
    rw [P'.source.geometry.epsilon_fixed q p]
    exact Finset.inf'_le P'.source.geometry.epsilon hmem
  have hle_inner (q : ℕ) (i : Fin m) (hi : i < p) :
      (Finset.Iic p).inf' ⟨p, hmem⟩ P'.source.geometry.epsilon ≤ (U q).selected.geometry.epsilon i := by
    rw [congr_fun (hepsilon q) i]
    rw [(B.narrowing q).inner_epsilon i (hi.trans hp_lt)]
    rw [P'.source.geometry.epsilon_fixed q i]
    exact Finset.inf'_le P'.source.geometry.epsilon (Finset.mem_Iic.mpr hi.le)
  refine ⟨{
    upgrade := U
    constant := K
    constant_bound := hconstant
    precision := κ
    precision_positive := hκ
    precision_bound := hprecision
    epsilon := (Finset.Iic p).inf' ⟨p, hmem⟩ P'.source.geometry.epsilon
    epsilon_positive := hpos
    epsilon_bound := hle_p
    epsilon_inner := hle_inner
    far := far
    far_gate := hgate
    lead := lead
    lead_nonneg := lead0
    far_ready := hready
    contourRequest := P'.request
    contour := P'.source.family
    contour_request := fun q => by
      rw [hcontour q, P'.source.request q]
    contour_test := fun q => by
      rw [hcontour q]
      exact P'.source.tests q
    selectedError := e
    selected_error := fun q u hu => by
      have hstart := (commonStart_le_narrowing _ _ (U q).selected).trans_lt hu
      rw [hcontour q, commonStart_of_contour (P'.source.request q) (P'.source.tests q)] at hstart
      rw [herror q]
      exact (h q).1 u ((P'.source.family.test q).cut_lt_of_commonStart_lt hstart).le
    selectedBound := max K' B.sideWeight
    selected_bound := fun q => by
      rw [hbound q]
      exact le_trans (h q).2.1 (le_max_left K' B.sideWeight)
    selected_weight := fun q => by
      rw [hweight q]
      exact le_trans (B.side_weight_bound q) (le_max_right K' B.sideWeight)
    selectedPolylog := N
    selected_polylog := fun q => by
      rw [hpolylog q]
      exact (h q).2.2.1
    selectedBuffer := Nb
    selected_buffer := fun q => by
      rw [hbuffer q]
      exact (h q).2.2.2
  }, rfl, rfl, fun _ => rfl, rfl, rfl⟩


theorem exists_working_upgrade_transport {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (P' : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (same : ∀ q, SamePacketPath (P.source.family.test q) (P'.source.family.test q))
    (lifts : ∀ q, (P'.source.evaluation q).lift = (P.source.evaluation q).lift)
    (B : CoupledProxyFamily P'.coupling.coupled)
    (hB : ProxyNarrowingControls B)
    (upgrade : PrecedingTransitionUpgrade P'.coupling.coupled B)
    {shift vOld v : ℝ} (shift0 : 0 ≤ shift)
    (anchor : ∀ q, (P'.source.family.test q).workingAnchor =
      (P.source.family.test q).workingAnchor + shift)
    (clock : ∃ t ∈ P.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (parentClock : ClockValuesAtMost P.coupling.control.far.threshold vOld)
    (clocks : ClockValuesAtMost (⟨B.far.threshold.comparisons ++ upgrade.far.threshold.comparisons⟩ :
      RateThreshold m) v)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∃ Uchild : WorkingChildUpgrade P c, Uchild.precision = upgrade.precision ∧
      ClockValuesAtMost Uchild.far (max vOld (v + 4)) ∧
      Uchild.lead = shift + upgrade.anchorMargin + 4 ∧
      Uchild.epsilon = (Finset.Iic p).inf' ⟨p, Finset.mem_Iic.mpr le_rfl⟩ P'.source.geometry.epsilon ∧ ∀ q,
      (Uchild.upgrade q).contourHistory = P'.source.history q ∧
      (Uchild.upgrade q).contourLevel = ⟨p.val + 1, hp⟩ := by
  have memberPath (q : ℕ) : SamePacketPath (P.source.family.test q) (P.member q).test :=
    samePacketPath_of_heq_family ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      (P.coupling.selection.request q) (P.coupling.selection.tests q)
  have hmemberPath (q : ℕ) : SamePacketPath (P.member q).test (P'.source.family.test q) := by
    rcases memberPath q with ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩
    rcases same q with ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩
    exact ⟨a₁.symm.trans b₁, a₂.symm.trans b₂, a₃.symm.trans b₃, a₄.symm.trans b₄, a₅.symm.trans b₅, a₆.symm.trans b₆⟩
  have keptLift (q : ℕ) : (P'.source.evaluation q).lift = ((P.member q).evaluation ()).lift :=
    (lifts q).trans (P.coupling.selection.lifts q).symm
  obtain ⟨far, X, hgate, numeric, hXnarrow, hXanchor, hXready, hfarReady⟩ :=
    exists_uniform_upgrade_far_atWorkingCut P hp P' same clock memberPath B upgrade clocks parentClock

  have hmemberTransport (q : ℕ) :=
    working_member_transport_far P hp P' B upgrade q (hmemberPath q) (X q)
      (hXnarrow q) (hXanchor q) (fun u hu => hXready q u hu)
  choose farQ hfarQ_to hfarQ_rooms hfarQ_upgrade using hmemberTransport

  have hmemberUpgrade (q : ℕ) :=
    working_member_upgrade_on_path P c hp P' hmemberPath keptLift B upgrade zero q (farQ q)
      (hfarQ_rooms q) (hfarQ_upgrade q)
  choose U hU using hmemberUpgrade

  have hUconstant (q : ℕ) := (hU q).1
  have hUprecision (q : ℕ) := (hU q).2.1
  have hUfar (q : ℕ) := (hU q).2.2.1
  have hUcontour (q : ℕ) := (hU q).2.2.2.1
  have hUepsilon (q : ℕ) := (hU q).2.2.2.2.1
  have hUerror (q : ℕ) := (hU q).2.2.2.2.2.1
  have hUbound (q : ℕ) := (hU q).2.2.2.2.2.2.1
  have hUweight (q : ℕ) := (hU q).2.2.2.2.2.2.2.1
  have hUpolylog (q : ℕ) := (hU q).2.2.2.2.2.2.2.2.1
  have hUbuffer (q : ℕ) := (hU q).2.2.2.2.2.2.2.2.2.1
  have hUlevel (q : ℕ) := (hU q).2.2.2.2.2.2.2.2.2.2

  have hconstant (q : ℕ) : (U q).constant ≤ upgrade.constant := by
    rw [hUconstant q]
  have hprecision (q : ℕ) : upgrade.precision ≤ (U q).precision := by
    rw [hUprecision q]
  have hcontour (q : ℕ) : (U q).contourHistory = P'.source.history q := by
    exact hUcontour q
  have hepsilon (q : ℕ) :
      (U q).selected.geometry.epsilon = (B.narrowing q).geometry.epsilon := by
    exact hUepsilon q
  have herror (q : ℕ) :
      (U q).selected.geometry.error = (B.narrowing q).geometry.error := by
    exact hUerror q
  have hbound (q : ℕ) :
      (U q).selected.geometry.constant = (B.narrowing q).geometry.constant := by
    exact hUbound q
  have hweight (q : ℕ) :
      (U q).selected.geometry.sideWeight = (B.narrowing q).geometry.sideWeight := by
    exact hUweight q
  have hpolylog (q : ℕ) :
      (U q).selected.geometry.polylogPower = (B.narrowing q).geometry.polylogPower := by
    exact hUpolylog q
  have hbuffer (q : ℕ) :
      (U q).selected.geometry.bufferPower = (B.narrowing q).geometry.bufferPower := by
    exact hUbuffer q
  let lead := shift + upgrade.anchorMargin + 4
  have lead0 : 0 ≤ lead := by dsimp [lead]; linarith [upgrade.anchorMargin_nonnegative]
  have hready (q : ℕ) (u : ℝ)
      (past : (P.source.family.test q).workingAnchor + lead ≤ u)
      (hu : far.Ready (P.source.family.test q).path u) :
      (U q).far.threshold.Ready (P.member q).test.path u := by
    obtain ⟨hstart, hX, hcontrol⟩ := hfarReady q u (by rw [anchor q]; dsimp [lead] at past; linarith) hu
    have hmember := hfarQ_to q u hstart hX hcontrol
    rw [hUfar q]
    exact hmember

  obtain ⟨Uchild, hprecU, hepsU, hUchild, hfarU, hleadU⟩ :=
    working_child_upgrade_of_members_on_far P hp P' B hB U upgrade.constant upgrade.precision
      upgrade.precision_positive hconstant hprecision hcontour hepsilon herror hbound hweight
      hpolylog hbuffer far hgate lead lead0 hready
  refine ⟨Uchild, hprecU, hfarU.symm ▸ numeric, hleadU, hepsU, fun q => ?_⟩
  rw [hUchild q]
  exact ⟨hcontour q, hUlevel q⟩

private theorem transportNarrowing_sidePower {R₀ R₁ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁} {j : Fin m}
    (e : R₀ = R₁) (h : HEq T₀ T₁) {N : AngularNarrowing T₁.geometry j} :
    (transportNarrowing e h N).geometry.sidePower = N.geometry.sidePower := by
  cases e
  obtain rfl := eq_of_heq h
  rfl

/-- Put the necessary clocks in the working lead when the parent does not list a clock.
The numerical levels of the far threshold still follow the parent comparisons.
Source: `03-separation.tex:91–112,1236–1287`; `04-calculus.tex:46–77,505–509`. -/
theorem exists_uniform_upgrade_far_atWorkingCut_withAdvance
    (P : TerminalWorkingPrefix D p ell) {c : ℝ} (hp : p.val + 1 < m)
    (P' : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (same : ∀ q, SamePacketPath (P.source.family.test q) (P'.source.family.test q))
    (memberPath : ∀ q, SamePacketPath (P.source.family.test q) (P.member q).test)
    (B : CoupledProxyFamily P'.coupling.coupled)
    (upgrade : PrecedingTransitionUpgrade P'.coupling.coupled B)
    {K : ℝ}
    (clock : ClockValuesAtMost (⟨B.far.threshold.comparisons ++ upgrade.far.threshold.comparisons⟩ :
      RateThreshold m) K)
    {extra : ℝ} (extra0 : 0 ≤ extra)
    (clockOrAdvance : (∃ t ∈ P.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∨ K ≤ extra)
    {vOld : ℝ} (parentClock : ClockValuesAtMost P.coupling.control.far.threshold vOld) :
    ∃ (far : RateThreshold m) (X : ℕ → ℝ), familyGate P.source.family far ∧
      ClockValuesAtMost far (max vOld (K + 4)) ∧
      (∀ q, (B.narrowing q).geometry.commonStart ≤ X q) ∧
      (∀ q, (P'.source.family.test q).workingAnchor + upgrade.anchorMargin ≤ X q) ∧
      (∀ q u, X q ≤ u → upgrade.far.threshold.Ready (P'.source.family.test q).path u) ∧
      ∀ q u, (P'.source.family.test q).workingAnchor + upgrade.anchorMargin + 4 + extra ≤ u →
        far.Ready (P.source.family.test q).path u →
        (P.member q).test.path.start < u ∧ X q + 1 ≤ u ∧
          (P.member q).control.far.threshold.Ready (P.member q).test.path u := by
  classical
  let H : RateThreshold m := ⟨B.far.threshold.comparisons ++ upgrade.far.threshold.comparisons⟩
  have gateH : familyGate P'.source.family H := gate_append B.far.expressions upgrade.far.expressions
  obtain ⟨T, forward⟩ := P'.coupling.control.forward_ready (Nat.succ_pos p.val) H gateH
  let left (q : ℕ) := clockReach (P'.source.family.test q).path H
    (max T ((P'.source.family.test q).workingAnchor + upgrade.anchorMargin))
  let X (q : ℕ) := left q + 2
  have base (q : ℕ) : max T ((P'.source.family.test q).workingAnchor + upgrade.anchorMargin) ≤ left q :=
    base_le_clockReach _ _ _
  have ray (q : ℕ) (u : ℝ) (hu : left q ≤ u) : H.Ready (P'.source.family.test q).path u := by
    have working := (P'.source.family.test q).commonStart_lt_workingAnchor
    have start := (le_max_right T _).trans ((base q).trans hu)
    refine forward q u (by linarith [upgrade.anchorMargin_nonnegative]) ((le_max_left _ _).trans
      ((base q).trans hu)) (fun e he hc => (clock_le_clockReach _ he hc).trans hu)
  have narrow (q : ℕ) : (B.narrowing q).geometry.commonStart ≤ X q := by
    have common := (P'.source.family.test q).commonStart_lt_workingAnchor
    have start := (le_max_right T _).trans (base q)
    have hreal := B.full_forward q (left q + 1) (by linarith [upgrade.anchorMargin_nonnegative])
      (fun u hu => (ready_append.mp (ray q u (by linarith))).1) (X q) (by dsimp [X]; linarith)
    exact ((real_mem_fullCoupledDomain_iff _ _ _).mp hreal).le
  let positions := farAt p H T 4
  let hasClock : Prop := ∃ t ∈ P.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor
  let publicPositions := if hasClock then positions else farAt p ⟨[]⟩ T 4
  let far : RateThreshold m :=
    ⟨P.coupling.control.far.threshold.comparisons ++ publicPositions.comparisons⟩
  have publicSubset : publicPositions.comparisons ⊆ positions.comparisons := by
    intro e he
    by_cases held : hasClock
    · simpa only [publicPositions, if_pos held] using he
    · apply List.mem_append_right
      simpa [publicPositions, held, farAt, clockShift] using he
  have positionType (e : RateExpression m × ℝ) (he : e ∈ positions.comparisons) :
      (e.1 = .sinceAnchor ∧ e.2 ≤ K + 4) ∨ e.1 = .logarithm (smallestBand p) := by
    rcases List.mem_append.mp he with hclock | hposition
    · obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hclock
      obtain ⟨hH, hkind⟩ := List.mem_filter.mp hentry
      have hclock := isClock_eq hkind
      have hvalue : entry.2 ≤ K := clock entry hH hclock
      exact Or.inl ⟨hclock, add_le_add hvalue le_rfl⟩
    · rw [List.mem_singleton] at hposition
      exact Or.inr (congrArg Prod.fst hposition)
  have gatePositions : familyGate P.source.family publicPositions := by
    by_cases held : hasClock
    · rw [show publicPositions = positions from if_pos held]
      obtain ⟨clockExpr, clockMem, clockEq⟩ := held
      have gateClock : familyGate P.source.family (farAt p H T 4) := by
        intro e he
        rcases positionType e he with ⟨hc, -⟩ | hlog
        · exact ⟨clockExpr, clockMem, hc.trans clockEq.symm⟩
        · obtain ⟨t, ht, kind⟩ := P.source.family.logarithm_comparisons (smallestBand p)
          exact ⟨t, ht, hlog.trans kind.symm⟩
      exact gateClock
    · rw [show publicPositions = farAt p ⟨[]⟩ T 4 from if_neg held]
      exact farAt_gate (A := P.source.family) (H := ⟨[]⟩) p (fun _ he => (List.not_mem_nil he).elim) T 4
  have gate : familyGate P.source.family far := by
    intro e he
    exact (List.mem_append.mp he).elim (P.coupling.control.far.expressions e) (gatePositions e)
  have clockBound : ClockValuesAtMost far (max vOld (K + 4)) := by
    intro e he hc
    rcases List.mem_append.mp he with member | position
    · exact (parentClock e member hc).trans (le_max_left _ _)
    · rcases positionType e (publicSubset position) with ⟨_, bound⟩ | bad
      · exact bound.trans (le_max_right _ _)
      · rw [hc] at bad
        cases bad
  refine ⟨far, X, gate, clockBound, narrow, fun q => ?_, fun q u hu => ?_, ?_⟩
  · have hbase := (le_max_right T _).trans (base q)
    dsimp [X]
    linarith
  · have h := ray q u (by dsimp [X] at hu; linarith)
    exact (ready_append.mp h).2
  · intro q u lead ready
    obtain ⟨hbase, hpos⟩ := (ready_append (H₁ := P.coupling.control.far.threshold)
      (H₂ := publicPositions)).mp ready
    have hworking : (P.source.family.test q).path.anchor < u := by
      have h := (P'.source.family.test q).working_anchor_after_tuning
      rw [← (same q).2.2.2.2.1] at h
      linarith [upgrade.anchorMargin_nonnegative]
    have hparentStart : (P.member q).test.path.start < u := by
      have ha := (P.member q).test.path.anchor_after_start
      rw [← (memberPath q).2.2.2.2.1] at ha
      exact ha.trans hworking
    have read : publicPositions.Ready (P'.source.family.test q).path u :=
      RateThreshold.ready_congr (same q).2.1 (same q).2.2.2.2.1 hpos
    have hdonorAnchor : (P'.source.family.test q).path.anchor < u := by
      rwa [← (same q).2.2.2.2.1]
    have hdonorStart := (P'.source.family.test q).path.anchor_after_start.trans hdonorAnchor
    have hfar : T + 4 ≤ u ∧ ∀ e ∈ H.comparisons, e.1 = .sinceAnchor →
        (P'.source.family.test q).path.anchor + e.2 + 4 ≤ u := by
      by_cases held : hasClock
      · exact farAt_ready (by simpa only [publicPositions, if_pos held] using read) hdonorStart
      · have column : (farAt p ⟨[]⟩ T 4).Ready (P'.source.family.test q).path u := by
          simpa only [publicPositions, if_neg held] using read
        refine ⟨(farAt_ready column hdonorStart).1, fun e he eq => ?_⟩
        have enough := clockOrAdvance.resolve_left held
        have anchor := (P'.source.family.test q).working_anchor_after_tuning
        linarith [clock e he eq, upgrade.anchorMargin_nonnegative]
    have hleft : left q < u - 3 := by
      refine clockReach_lt (max_lt (by linarith [hfar.1]) ?_) (fun e he hc => ?_)
      · linarith
      · linarith [hfar.2 e he hc]
    have memberReady : (P.member q).control.far.threshold.Ready (P.member q).test.path u := by
      rw [P.coupling.far q]
      exact RateThreshold.ready_congr (memberPath q).2.1 (memberPath q).2.2.2.2.1 hbase
    exact ⟨hparentStart, by dsimp [X]; linarith, memberReady⟩

set_option maxHeartbeats 1000000 in
theorem working_member_upgrade_on_path_withSidePower {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (P' : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (path : ∀ q, SamePacketPath (P.member q).test (P'.source.family.test q))
    (lifts : ∀ q, (P'.source.evaluation q).lift = ((P.member q).evaluation ()).lift)
    (B : CoupledProxyFamily P'.coupling.coupled)
    (upgrade : PrecedingTransitionUpgrade P'.coupling.coupled B)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (q : ℕ) (far : CoupledFarThreshold (P.member q).coupled)
    (hstarts : ∀ u, (P.member q).test.path.start < u →
      far.threshold.Ready (P.member q).test.path u →
        ∀ sign j, ((B.narrowing q).geometry.room sign j).start < u)
    (hready : ∀ u, (B.narrowing q).geometry.commonStart < u →
      far.threshold.Ready (P.member q).test.path u →
        (P'.source.family.test q).workingAnchor + upgrade.anchorMargin ≤ u ∧
          upgrade.far.threshold.Ready (P'.source.family.test q).path u) :
    ∃ U : EarlierChildUpgrade (P.member q) c,
      U.constant = upgrade.constant ∧ U.precision = upgrade.precision ∧ U.far = far ∧
      U.contourHistory = P'.source.history q ∧
      U.selected.geometry.epsilon = (B.narrowing q).geometry.epsilon ∧
      U.selected.geometry.error = (B.narrowing q).geometry.error ∧
      U.selected.geometry.constant = (B.narrowing q).geometry.constant ∧
      U.selected.geometry.sideWeight = (B.narrowing q).geometry.sideWeight ∧
      U.selected.geometry.polylogPower = (B.narrowing q).geometry.polylogPower ∧
      U.selected.geometry.bufferPower = (B.narrowing q).geometry.bufferPower ∧
      U.contourLevel = ⟨p.val + 1, hp⟩ ∧
      U.selected.geometry.sidePower = (B.narrowing q).geometry.sidePower := by
  have hsame_fam := path q
  have hcontour_path : SamePacketPath (P.member q).test
      ((D.pathSupply.state (P'.source.history q)).family.test ()) :=
    samePacketPath_of_heq_family hsame_fam
      (P'.source.request q) (P'.source.tests q)
  let N_selected := transportNarrowing (P'.source.request q) (P'.source.tests q) (B.narrowing q)
  let U : EarlierChildUpgrade (P.member q) c :=
    { zero := zero
      contourHistory := P'.source.history q
      contour_path := hcontour_path
      contour_order := by
        rw [P'.source.request q]
        exact P'.coupling.control.taylor_order (Nat.succ_pos p.val)
      contourLevel := ⟨p.val + 1, hp⟩
      contour_level := Nat.le_succ p.val
      selected := N_selected
      domain := fun sign => {z ∈ precedingFringeTargets B q sign (Nat.succ_pos p.val) |
        (P'.source.family.test q).InWindow P'.coupling.coupled.bounds.threshold z.re}
      raw := fun sign =>
        { lift := ((P'.source.evaluation q).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
              prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩).lift
          jet := ((P'.source.evaluation q).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
              prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩).jet
          locally_represented := by
            intro z hz
            rw [child_label_next_prefix p ell c hp]
            have hdom : ∀ w, w ∈ {z ∈ precedingFringeTargets B q sign (Nat.succ_pos p.val) |
                (P'.source.family.test q).InWindow P'.coupling.coupled.bounds.threshold z.re} →
                w ∈ (P'.source.evaluation q).domain sign
                  ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
                    prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩ := fun w hw =>
              precedingFringe_mem_familyEvalDomain P' B q sign w hw.1 hw.2
            obtain ⟨W, r, hWo, hzW, htag, h⟩ :=
              ((P'.source.evaluation q).raw sign
                ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
                  prefixCoefficients (Function.update ell p c)
                    ⟨p.val + 1, hp⟩⟩).locally_represented z (hdom z hz)
            refine ⟨W, r, hWo, hzW, htag, fun w hw => ?_⟩
            rw [ZeroTargets.samePacketPath_input_eq (P.member q).test (P'.source.family.test q) hsame_fam]
            exact h w ⟨hw.1, hdom w hw.2⟩ }
      lift := fun sign => by
        show ((P'.source.evaluation q).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
              prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩).lift
          = (((P.member q).evaluation ()).raw sign
            (PacketLabel.child p (prefixCoefficients ell p) c)).lift
        rw [child_label_next_prefix p ell c hp]
        have e1 := (P'.source.evaluation q).raw_lift sign (⟨p.val + 1, hp⟩ : Fin m)
          (prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩)
        have e2 := ((P.member q).evaluation ()).raw_lift sign (⟨p.val + 1, hp⟩ : Fin m)
          (prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩)
        have e_lift : (P'.source.evaluation q).lift sign ⟨p.val + 1, hp⟩
            = ((P.member q).evaluation ()).lift sign ⟨p.val + 1, hp⟩ := by
          rw [lifts q]
        rw [e1, e_lift]
        exact e2.symm
      constant := upgrade.constant
      constant_positive := upgrade.constant_positive
      precision := upgrade.precision
      precision_positive := upgrade.precision_positive
      far := far
      selected_ready := fun u hu hfar sign j => by
        rw [transportNarrowing_room (P'.source.request q) (P'.source.tests q)]
        exact hstarts u ((P.member q).test.geometry.path_start.trans_lt hu) hfar sign j
      covers_fringe := fun sign z hfr hgt hfar => by
        rw [transportNarrowing_room (P'.source.request q) (P'.source.tests q)] at hfr hgt
        have hstart : (B.narrowing q).geometry.commonStart < z.re := by
          have h : ((B.narrowing q).geometry.room sign p).start < z.re := hfr.1.1
          rwa [(B.narrowing q).geometry.common_start] at h
        obtain ⟨hanchor, hupg⟩ := hready z.re hstart hfar
        exact ⟨familyNarrowingFringe_mem_precedingTargets P' B q sign z hfr hgt,
          ((sub_le_self _ P'.request.backstep_nonnegative).trans
            (le_add_of_nonneg_right upgrade.anchorMargin_nonnegative)).trans hanchor,
          upgrade.far.packet_ready q z.re hupg⟩
      bound := fun sign z hfr hgt hfar => by
        rw [transportNarrowing_room (P'.source.request q) (P'.source.tests q)] at hfr hgt
        have hmem := familyNarrowingFringe_mem_precedingTargets P' B q sign z hfr hgt
        have hstart : (B.narrowing q).geometry.commonStart < z.re := by
          have h : ((B.narrowing q).geometry.room sign p).start < z.re := hfr.1.1
          rwa [(B.narrowing q).geometry.common_start] at h
        obtain ⟨hanchor, hupg⟩ := hready z.re hstart hfar
        have hb := upgrade.bound q sign (Nat.succ_pos p.val) z hmem hanchor hupg
        rw [ZeroTargets.previousLevel_succ_eq p hp (Nat.succ_pos p.val)] at hb
        rw [← ZeroTargets.samePacketPath_joinCost_eq (P.member q).test (P'.source.family.test q) hsame_fam p z.re] at hb
        exact hb }
  refine ⟨U, rfl, rfl, rfl, rfl,
    transportNarrowing_epsilon _ _,
    transportNarrowing_error _ _,
    transportNarrowing_constant _ _,
    transportNarrowing_sideWeight _ _,
    transportNarrowing_polylogPower _ _,
    transportNarrowing_bufferPower _ _, rfl, transportNarrowing_sidePower _ _⟩


theorem working_child_upgrade_of_members_on_far_withAllBandEpsilon {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) {c : ℝ} (hp : p.val + 1 < m)
    (P' : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (B : CoupledProxyFamily P'.coupling.coupled) (hB : ProxyNarrowingControls B)
    (U : ∀ q, EarlierChildUpgrade (P.member q) c) (K κ : ℝ) (hκ : 0 < κ)
    (hconstant : ∀ q, (U q).constant ≤ K) (hprecision : ∀ q, κ ≤ (U q).precision)
    (hcontour : ∀ q, (U q).contourHistory = P'.source.history q)
    (hepsilon : ∀ q, (U q).selected.geometry.epsilon = (B.narrowing q).geometry.epsilon)
    (herror : ∀ q, (U q).selected.geometry.error = (B.narrowing q).geometry.error)
    (hbound : ∀ q, (U q).selected.geometry.constant = (B.narrowing q).geometry.constant)
    (hweight : ∀ q, (U q).selected.geometry.sideWeight = (B.narrowing q).geometry.sideWeight)
    (hpolylog : ∀ q,
      (U q).selected.geometry.polylogPower = (B.narrowing q).geometry.polylogPower)
    (hbuffer : ∀ q, (U q).selected.geometry.bufferPower = (B.narrowing q).geometry.bufferPower)
    (far : RateThreshold m) (hgate : familyGate P.source.family far)
    (lead : ℝ) (lead0 : 0 ≤ lead)
    (hready : ∀ q u, (P.source.family.test q).workingAnchor + lead ≤ u →
      far.Ready (P.source.family.test q).path u →
      (U q).far.threshold.Ready (P.member q).test.path u) :
    ∃ Uc : WorkingChildUpgrade P c, Uc.precision = κ ∧
      Uc.epsilon = Finset.univ.inf' ⟨p, Finset.mem_univ p⟩ P'.source.geometry.epsilon ∧ (∀ q, Uc.upgrade q = U q) ∧ Uc.far = far ∧ Uc.lead = lead := by
  rcases hB with ⟨e, K', N, Nb, h⟩
  have hp_lt : p < ⟨p.val + 1, hp⟩ := Nat.lt_succ_self p.val
  have hmem : (p : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ p
  have hpos : (0 : ℝ) < Finset.univ.inf' ⟨p, hmem⟩ P'.source.geometry.epsilon :=
    (Finset.lt_inf'_iff ⟨p, hmem⟩).2 fun j _ => P'.source.geometry.epsilon_positive j
  have hle_p (q : ℕ) :
      Finset.univ.inf' ⟨p, hmem⟩ P'.source.geometry.epsilon ≤ (U q).selected.geometry.epsilon p := by
    rw [congr_fun (hepsilon q) p]
    rw [(B.narrowing q).inner_epsilon p hp_lt]
    rw [P'.source.geometry.epsilon_fixed q p]
    exact Finset.inf'_le P'.source.geometry.epsilon (Finset.mem_univ p)
  have hle_inner (q : ℕ) (i : Fin m) (hi : i < p) :
      Finset.univ.inf' ⟨p, hmem⟩ P'.source.geometry.epsilon ≤ (U q).selected.geometry.epsilon i := by
    rw [congr_fun (hepsilon q) i]
    rw [(B.narrowing q).inner_epsilon i (hi.trans hp_lt)]
    rw [P'.source.geometry.epsilon_fixed q i]
    exact Finset.inf'_le P'.source.geometry.epsilon (Finset.mem_univ i)
  refine ⟨{
    upgrade := U
    constant := K
    constant_bound := hconstant
    precision := κ
    precision_positive := hκ
    precision_bound := hprecision
    epsilon := Finset.univ.inf' ⟨p, hmem⟩ P'.source.geometry.epsilon
    epsilon_positive := hpos
    epsilon_bound := hle_p
    epsilon_inner := hle_inner
    far := far
    far_gate := hgate
    lead := lead
    lead_nonneg := lead0
    far_ready := hready
    contourRequest := P'.request
    contour := P'.source.family
    contour_request := fun q => by
      rw [hcontour q, P'.source.request q]
    contour_test := fun q => by
      rw [hcontour q]
      exact P'.source.tests q
    selectedError := e
    selected_error := fun q u hu => by
      have hstart := (commonStart_le_narrowing _ _ (U q).selected).trans_lt hu
      rw [hcontour q, commonStart_of_contour (P'.source.request q) (P'.source.tests q)] at hstart
      rw [herror q]
      exact (h q).1 u ((P'.source.family.test q).cut_lt_of_commonStart_lt hstart).le
    selectedBound := max K' B.sideWeight
    selected_bound := fun q => by
      rw [hbound q]
      exact le_trans (h q).2.1 (le_max_left K' B.sideWeight)
    selected_weight := fun q => by
      rw [hweight q]
      exact le_trans (B.side_weight_bound q) (le_max_right K' B.sideWeight)
    selectedPolylog := N
    selected_polylog := fun q => by
      rw [hpolylog q]
      exact (h q).2.2.1
    selectedBuffer := Nb
    selected_buffer := fun q => by
      rw [hbuffer q]
      exact (h q).2.2.2
  }, rfl, rfl, fun _ => rfl, rfl, rfl⟩


theorem exists_working_upgrade_transport_withAdvance {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (P' : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (same : ∀ q, SamePacketPath (P.source.family.test q) (P'.source.family.test q))
    (lifts : ∀ q, (P'.source.evaluation q).lift = (P.source.evaluation q).lift)
    (B : CoupledProxyFamily P'.coupling.coupled)
    (hB : ProxyNarrowingControls B)
    (upgrade : PrecedingTransitionUpgrade P'.coupling.coupled B)
    {shift vOld v : ℝ} (shift0 : 0 ≤ shift)
    (anchor : ∀ q, (P'.source.family.test q).workingAnchor =
      (P.source.family.test q).workingAnchor + shift)
    (parentClock : ClockValuesAtMost P.coupling.control.far.threshold vOld)
    (clocks : ClockValuesAtMost (⟨B.far.threshold.comparisons ++ upgrade.far.threshold.comparisons⟩ :
      RateThreshold m) v)
    {extra : ℝ} (extra0 : 0 ≤ extra)
    (clockOrAdvance : (∃ t ∈ P.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∨ v ≤ extra)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∃ Uchild : WorkingChildUpgrade P c, Uchild.precision = upgrade.precision ∧
      ClockValuesAtMost Uchild.far (max vOld (v + 4)) ∧
      Uchild.lead = shift + upgrade.anchorMargin + 4 + extra ∧
      Uchild.epsilon = Finset.univ.inf' ⟨p, Finset.mem_univ p⟩ P'.source.geometry.epsilon ∧ ∀ q,
      (Uchild.upgrade q).contourHistory = P'.source.history q ∧
      (Uchild.upgrade q).contourLevel = ⟨p.val + 1, hp⟩ ∧
      (Uchild.upgrade q).selected.geometry.sideWeight = (B.narrowing q).geometry.sideWeight ∧
      (Uchild.upgrade q).selected.geometry.sidePower = (B.narrowing q).geometry.sidePower := by
  have memberPath (q : ℕ) : SamePacketPath (P.source.family.test q) (P.member q).test :=
    samePacketPath_of_heq_family ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      (P.coupling.selection.request q) (P.coupling.selection.tests q)
  have hmemberPath (q : ℕ) : SamePacketPath (P.member q).test (P'.source.family.test q) := by
    rcases memberPath q with ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩
    rcases same q with ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩
    exact ⟨a₁.symm.trans b₁, a₂.symm.trans b₂, a₃.symm.trans b₃, a₄.symm.trans b₄, a₅.symm.trans b₅, a₆.symm.trans b₆⟩
  have keptLift (q : ℕ) : (P'.source.evaluation q).lift = ((P.member q).evaluation ()).lift :=
    (lifts q).trans (P.coupling.selection.lifts q).symm
  obtain ⟨far, X, hgate, numeric, hXnarrow, hXanchor, hXready, hfarReady⟩ :=
    exists_uniform_upgrade_far_atWorkingCut_withAdvance P hp P' same memberPath B upgrade clocks extra0 clockOrAdvance parentClock

  have hmemberTransport (q : ℕ) :=
    working_member_transport_far P hp P' B upgrade q (hmemberPath q) (X q)
      (hXnarrow q) (hXanchor q) (fun u hu => hXready q u hu)
  choose farQ hfarQ_to hfarQ_rooms hfarQ_upgrade using hmemberTransport

  have hmemberUpgrade (q : ℕ) :=
    working_member_upgrade_on_path_withSidePower P c hp P' hmemberPath keptLift B upgrade zero q (farQ q)
      (hfarQ_rooms q) (hfarQ_upgrade q)
  choose U hU using hmemberUpgrade

  have hUconstant (q : ℕ) := (hU q).1
  have hUprecision (q : ℕ) := (hU q).2.1
  have hUfar (q : ℕ) := (hU q).2.2.1
  have hUcontour (q : ℕ) := (hU q).2.2.2.1
  have hUepsilon (q : ℕ) := (hU q).2.2.2.2.1
  have hUerror (q : ℕ) := (hU q).2.2.2.2.2.1
  have hUbound (q : ℕ) := (hU q).2.2.2.2.2.2.1
  have hUweight (q : ℕ) := (hU q).2.2.2.2.2.2.2.1
  have hUpolylog (q : ℕ) := (hU q).2.2.2.2.2.2.2.2.1
  have hUbuffer (q : ℕ) := (hU q).2.2.2.2.2.2.2.2.2.1
  have hUlevel (q : ℕ) := (hU q).2.2.2.2.2.2.2.2.2.2.1
  have hUpower (q : ℕ) := (hU q).2.2.2.2.2.2.2.2.2.2.2

  have hconstant (q : ℕ) : (U q).constant ≤ upgrade.constant := by
    rw [hUconstant q]
  have hprecision (q : ℕ) : upgrade.precision ≤ (U q).precision := by
    rw [hUprecision q]
  have hcontour (q : ℕ) : (U q).contourHistory = P'.source.history q := by
    exact hUcontour q
  have hepsilon (q : ℕ) :
      (U q).selected.geometry.epsilon = (B.narrowing q).geometry.epsilon := by
    exact hUepsilon q
  have herror (q : ℕ) :
      (U q).selected.geometry.error = (B.narrowing q).geometry.error := by
    exact hUerror q
  have hbound (q : ℕ) :
      (U q).selected.geometry.constant = (B.narrowing q).geometry.constant := by
    exact hUbound q
  have hweight (q : ℕ) :
      (U q).selected.geometry.sideWeight = (B.narrowing q).geometry.sideWeight := by
    exact hUweight q
  have hpolylog (q : ℕ) :
      (U q).selected.geometry.polylogPower = (B.narrowing q).geometry.polylogPower := by
    exact hUpolylog q
  have hbuffer (q : ℕ) :
      (U q).selected.geometry.bufferPower = (B.narrowing q).geometry.bufferPower := by
    exact hUbuffer q
  let lead := shift + upgrade.anchorMargin + 4 + extra
  have lead0 : 0 ≤ lead := by dsimp [lead]; linarith [upgrade.anchorMargin_nonnegative]
  have hready (q : ℕ) (u : ℝ)
      (past : (P.source.family.test q).workingAnchor + lead ≤ u)
      (hu : far.Ready (P.source.family.test q).path u) :
      (U q).far.threshold.Ready (P.member q).test.path u := by
    obtain ⟨hstart, hX, hcontrol⟩ := hfarReady q u (by rw [anchor q]; dsimp [lead] at past; linarith) hu
    have hmember := hfarQ_to q u hstart hX hcontrol
    rw [hUfar q]
    exact hmember

  obtain ⟨Uchild, hprecU, hepsU, hUchild, hfarU, hleadU⟩ :=
    working_child_upgrade_of_members_on_far_withAllBandEpsilon P hp P' B hB U upgrade.constant upgrade.precision
      upgrade.precision_positive hconstant hprecision hcontour hepsilon herror hbound hweight
      hpolylog hbuffer far hgate lead lead0 hready
  refine ⟨Uchild, hprecU, hfarU.symm ▸ numeric, hleadU, hepsU, fun q => ?_⟩
  rw [hUchild q]
  exact ⟨hcontour q, hUlevel q, hweight q, hUpower q⟩

#print axioms exists_uniform_upgrade_far_atWorkingCut_withAdvance
theorem exists_working_upgrade_transport_withAdvanceAtPrefix {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (P' : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (same : ∀ q, SamePacketPath (P.source.family.test q) (P'.source.family.test q))
    (lifts : ∀ q, (P'.source.evaluation q).lift = (P.source.evaluation q).lift)
    (B : CoupledProxyFamily P'.coupling.coupled)
    (hB : ProxyNarrowingControls B)
    (upgrade : PrecedingTransitionUpgrade P'.coupling.coupled B)
    {shift vOld v : ℝ} (shift0 : 0 ≤ shift)
    (anchor : ∀ q, (P'.source.family.test q).workingAnchor =
      (P.source.family.test q).workingAnchor + shift)
    (parentClock : ClockValuesAtMost P.coupling.control.far.threshold vOld)
    (clocks : ClockValuesAtMost (⟨B.far.threshold.comparisons ++ upgrade.far.threshold.comparisons⟩ :
      RateThreshold m) v)
    {extra : ℝ} (extra0 : 0 ≤ extra)
    (clockOrAdvance : (∃ t ∈ P.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∨ v ≤ extra)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∃ Uchild : WorkingChildUpgrade P c, Uchild.precision = upgrade.precision ∧
      ClockValuesAtMost Uchild.far (max vOld (v + 4)) ∧
      Uchild.lead = shift + upgrade.anchorMargin + 4 + extra ∧
      Uchild.epsilon = (Finset.Iic p).inf' ⟨p, Finset.mem_Iic.mpr le_rfl⟩ P'.source.geometry.epsilon ∧ ∀ q,
      (Uchild.upgrade q).contourHistory = P'.source.history q ∧
      (Uchild.upgrade q).contourLevel = ⟨p.val + 1, hp⟩ ∧
      (Uchild.upgrade q).selected.geometry.sideWeight = (B.narrowing q).geometry.sideWeight ∧
      (Uchild.upgrade q).selected.geometry.sidePower = (B.narrowing q).geometry.sidePower := by
  have memberPath (q : ℕ) : SamePacketPath (P.source.family.test q) (P.member q).test :=
    samePacketPath_of_heq_family ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      (P.coupling.selection.request q) (P.coupling.selection.tests q)
  have hmemberPath (q : ℕ) : SamePacketPath (P.member q).test (P'.source.family.test q) := by
    rcases memberPath q with ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩
    rcases same q with ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩
    exact ⟨a₁.symm.trans b₁, a₂.symm.trans b₂, a₃.symm.trans b₃, a₄.symm.trans b₄, a₅.symm.trans b₅, a₆.symm.trans b₆⟩
  have keptLift (q : ℕ) : (P'.source.evaluation q).lift = ((P.member q).evaluation ()).lift :=
    (lifts q).trans (P.coupling.selection.lifts q).symm
  obtain ⟨far, X, hgate, numeric, hXnarrow, hXanchor, hXready, hfarReady⟩ :=
    exists_uniform_upgrade_far_atWorkingCut_withAdvance P hp P' same memberPath B upgrade clocks extra0 clockOrAdvance parentClock

  have hmemberTransport (q : ℕ) :=
    working_member_transport_far P hp P' B upgrade q (hmemberPath q) (X q)
      (hXnarrow q) (hXanchor q) (fun u hu => hXready q u hu)
  choose farQ hfarQ_to hfarQ_rooms hfarQ_upgrade using hmemberTransport

  have hmemberUpgrade (q : ℕ) :=
    working_member_upgrade_on_path_withSidePower P c hp P' hmemberPath keptLift B upgrade zero q (farQ q)
      (hfarQ_rooms q) (hfarQ_upgrade q)
  choose U hU using hmemberUpgrade

  have hUconstant (q : ℕ) := (hU q).1
  have hUprecision (q : ℕ) := (hU q).2.1
  have hUfar (q : ℕ) := (hU q).2.2.1
  have hUcontour (q : ℕ) := (hU q).2.2.2.1
  have hUepsilon (q : ℕ) := (hU q).2.2.2.2.1
  have hUerror (q : ℕ) := (hU q).2.2.2.2.2.1
  have hUbound (q : ℕ) := (hU q).2.2.2.2.2.2.1
  have hUweight (q : ℕ) := (hU q).2.2.2.2.2.2.2.1
  have hUpolylog (q : ℕ) := (hU q).2.2.2.2.2.2.2.2.1
  have hUbuffer (q : ℕ) := (hU q).2.2.2.2.2.2.2.2.2.1
  have hUlevel (q : ℕ) := (hU q).2.2.2.2.2.2.2.2.2.2.1
  have hUpower (q : ℕ) := (hU q).2.2.2.2.2.2.2.2.2.2.2

  have hconstant (q : ℕ) : (U q).constant ≤ upgrade.constant := by
    rw [hUconstant q]
  have hprecision (q : ℕ) : upgrade.precision ≤ (U q).precision := by
    rw [hUprecision q]
  have hcontour (q : ℕ) : (U q).contourHistory = P'.source.history q := by
    exact hUcontour q
  have hepsilon (q : ℕ) :
      (U q).selected.geometry.epsilon = (B.narrowing q).geometry.epsilon := by
    exact hUepsilon q
  have herror (q : ℕ) :
      (U q).selected.geometry.error = (B.narrowing q).geometry.error := by
    exact hUerror q
  have hbound (q : ℕ) :
      (U q).selected.geometry.constant = (B.narrowing q).geometry.constant := by
    exact hUbound q
  have hweight (q : ℕ) :
      (U q).selected.geometry.sideWeight = (B.narrowing q).geometry.sideWeight := by
    exact hUweight q
  have hpolylog (q : ℕ) :
      (U q).selected.geometry.polylogPower = (B.narrowing q).geometry.polylogPower := by
    exact hUpolylog q
  have hbuffer (q : ℕ) :
      (U q).selected.geometry.bufferPower = (B.narrowing q).geometry.bufferPower := by
    exact hUbuffer q
  let lead := shift + upgrade.anchorMargin + 4 + extra
  have lead0 : 0 ≤ lead := by dsimp [lead]; linarith [upgrade.anchorMargin_nonnegative]
  have hready (q : ℕ) (u : ℝ)
      (past : (P.source.family.test q).workingAnchor + lead ≤ u)
      (hu : far.Ready (P.source.family.test q).path u) :
      (U q).far.threshold.Ready (P.member q).test.path u := by
    obtain ⟨hstart, hX, hcontrol⟩ := hfarReady q u (by rw [anchor q]; dsimp [lead] at past; linarith) hu
    have hmember := hfarQ_to q u hstart hX hcontrol
    rw [hUfar q]
    exact hmember

  obtain ⟨Uchild, hprecU, hepsU, hUchild, hfarU, hleadU⟩ :=
    working_child_upgrade_of_members_on_far P hp P' B hB U upgrade.constant upgrade.precision
      upgrade.precision_positive hconstant hprecision hcontour hepsilon herror hbound hweight
      hpolylog hbuffer far hgate lead lead0 hready
  refine ⟨Uchild, hprecU, hfarU.symm ▸ numeric, hleadU, hepsU, fun q => ?_⟩
  rw [hUchild q]
  exact ⟨hcontour q, hUlevel q, hweight q, hUpower q⟩

#print axioms exists_uniform_upgrade_far_atWorkingCut_withAdvance
#print axioms exists_working_upgrade_transport_withAdvanceAtPrefix
#print axioms exists_working_upgrade_transport_withAdvance

#print axioms exists_working_upgrade_transport

end Hilbert16.CleanRoom
