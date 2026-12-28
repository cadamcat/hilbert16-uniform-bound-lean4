import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberSpeedPremise
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.TerminalGapSpeed
import Hilbert16.CleanRoom.Calculus.TerminalGrowthGeometryClock
import Hilbert16.CleanRoom.Calculus.TerminalOuterProxyClock
import Hilbert16.CleanRoom.Calculus.TerminalOuterShapeClock
import Hilbert16.CleanRoom.Calculus.TerminalProxyGrowthClock
import Hilbert16.CleanRoom.Calculus.TerminalRawGrowthClock
import Hilbert16.CleanRoom.Calculus.TerminalRecouplingClock
import Hilbert16.CleanRoom.Calculus.TerminalShiftedUpgradeClock
import Hilbert16.CleanRoom.Calculus.TerminalTailShiftClock
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeOnTail
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ProxyAnchorProduct.CouplingReindex
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CoupledGrowthPropagation
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.Pending.ProxyCutFrontierCommon
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.ShiftedCopies
import Hilbert16.Separation.SourceEnvelopePackage
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.PrelimPackage
/-! # Preceding-transition upgrades on selected working windows
Source: `03-separation.tex:321–500,799–930,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Separation Hilbert16.RootTargets
open Hilbert16.PackageProofs.FirstLeafProbeFamilies
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

/-- The selected prefix supplies a proxy with the inherited clock, and
proxy growth controlled by the depth, the fixed local window, and the
lower rate bound of the datum. -/
theorem exists_working_proxy_and_growth (P : TerminalWorkingPrefix D p ell) (hp : 0 < p.val)
    (zero : CoupledSubtreeZero C p ell) {v : ℝ} (v0 : 0 ≤ v)
    (controlClock : ClockValuesAtMost P.coupling.control.far.threshold v)
    (boundsClock : ClockValuesAtMost P.coupling.coupled.bounds.threshold v)
    (innerClock : ∀ h, ClockValuesAtMost (P.coupling.control.inner_proxies h).far.threshold v)
    (innerOffset : ∀ h, (P.coupling.control.inner_proxies h).offset = 0) (absorbWeight : Bool := false) :
    let step := D.uniform_forward_anchors.rateConstant * Real.log 3 + |P.request.safeIntervalLength|
    let K := max v (coupledGrowthClockBound v step p.val)
    ∃ (B : CoupledProxyFamily P.coupling.coupled) (g : CoupledProxyGrowth P.coupling.coupled B),
      ProxyNarrowingControls B ∧
      B.comparison = outerComparisonFactor m P.coupling.control.sideWeight absorbWeight ∧
      PreliminaryCoupledDecay P.coupling.coupled B ∧
      ClockValuesAtMost B.far.threshold K ∧ ClockValuesAtMost g.far.threshold K ∧
      g.backstep ≤ max (coupledGrowthWidth 0 step p.val) 1 := by
  dsimp only
  let G := P.coupling.coupled
  let Q := P.coupling.control
  let step := D.uniform_forward_anchors.rateConstant * Real.log 3 + |P.request.safeIntervalLength|
  let K := max v (coupledGrowthClockBound v step p.val)
  obtain ⟨env⟩ := Packages.separation_source_envelope_proof G Q
  obtain ⟨B, proxyClock, narrowing, _, comparison⟩ := exists_controlled_coupled_proxy_family_explicit_clockWithin
    G Q env hp controlClock absorbWeight
  obtain ⟨raw, width, rawClock⟩ := exists_coupled_raw_growth_clockWithin G Q
    D.uniform_forward_anchors.rateConstant_positive P.source.rate v0 controlClock boundsClock innerClock innerOffset
  have proxyClock' : ClockValuesAtMost B.far.threshold K := proxyClock.mono (le_max_left _ _)
  have rawClock' : ClockValuesAtMost raw.threshold K := rawClock.mono (le_max_right _ _)
  obtain ⟨g, backstep, growClock⟩ := exists_coupled_proxy_growth_clockWithin G Q B raw hp proxyClock' rawClock'
  have prelim := Packages.separation_zero_subtree_preliminary_proof D D.pathSupply G P.coupling.selection Q B zero
  exact ⟨B, g, narrowing, comparison, prelim, proxyClock', growClock, backstep.trans_le (max_le_max_right _ width)⟩

theorem exists_working_shift_window_after (P : TerminalWorkingPrefix D p ell)
    (B : CoupledProxyFamily P.coupling.coupled) (g : CoupledProxyGrowth _ B) (first : ℕ)
    {V width : ℝ} (proxyClock : ClockValuesAtMost B.far.threshold V)
    (growthClock : ClockValuesAtMost g.far.threshold V) (growthWidth : g.backstep ≤ width) :
    let back := max P.request.backstep
      (P.request.safeIntervalLength + D.uniform_forward_anchors.rateConstant * Real.log 4 + 1)
    let shift := back + (max 0 V + max 0 width + 4)
    ∃ N : ℕ, first ≤ N ∧ CoupledShiftWindow (probeCoupledReindex P.coupling.coupled (fun q : ℕ => q + N))
      (terminalProxyOnMembers B (fun q : ℕ => q + N)) (terminalProxyGrowthOnMembers g (fun q : ℕ => q + N)) back shift := by
  intro back shift
  let A := P.source.family
  let extra := max 0 V
  have hExtra : 0 ≤ extra := le_max_left _ _
  have hWidth : 0 ≤ max 0 width := le_max_left _ _
  have hshift : back ≤ shift := by dsimp [shift, extra]; linarith
  obtain ⟨regular, hregularClock, hRegular⟩ :=
    proxy_barrier_regular_of_ready_clockWithin B (proxyClock.mono (le_max_right 0 V))
  let H : RateThreshold m := ⟨B.far.threshold.comparisons ++
    (g.far.threshold.comparisons ++ regular.threshold.comparisons)⟩
  have gate : familyGate A H :=
    gate_append B.far.expressions (gate_append g.far.expressions regular.expressions)
  have clocks : ClockValuesAtMost H extra := by
    have h := clockValuesAtMost_append (proxyClock.mono (le_max_right 0 V))
      (clockValuesAtMost_append (growthClock.mono (le_max_right 0 V)) hregularClock)
    simpa only [H, extra, max_self] using h
  obtain ⟨Nready, hReady⟩ := eventually_ready_of_clockValuesAtMost A P.source.forward
    P.source.clock_split H gate clocks
  obtain ⟨T, hFrontier⟩ := proxy_cut_frontier_clean_common B
  obtain ⟨Nfloor, hFloor⟩ := eventually_atTop.1 (P.source.anchors_far.eventually_ge_atTop T)
  let N := max first (max Nready Nfloor)
  have ready (q : ℕ) (hq : N ≤ q) (u : ℝ)
      (hu : (A.test q).workingAnchor + extra + 1 ≤ u) :
      B.far.threshold.Ready (A.test q).path u ∧
        g.far.threshold.Ready (A.test q).path u ∧ regular.threshold.Ready (A.test q).path u := by
    have hall := hReady q (((le_max_left _ _).trans (le_max_right _ _)).trans hq) u (by
      dsimp [extra] at hExtra hu ⊢
      rw [max_eq_right hExtra]
      linarith)
    obtain ⟨proxy, rest⟩ := (ready_append (H₁ := B.far.threshold)
      (H₂ := ⟨g.far.threshold.comparisons ++ regular.threshold.comparisons⟩)).mp hall
    exact ⟨proxy, (ready_append (H₁ := g.far.threshold) (H₂ := regular.threshold)).mp rest⟩
  have narrow (q : ℕ) (hq : N ≤ q) :
      (B.narrowing q).geometry.commonStart < (A.test q).workingAnchor + extra + 3 := by
    let a := (A.test q).workingAnchor + extra + 2
    have hstart : (A.test q).geometry.commonStart ≤ a := by
      have h := (A.test q).commonStart_lt_workingAnchor
      dsimp [a]
      linarith
    have hray : ∀ u, a - 1 ≤ u → B.far.threshold.Ready (A.test q).path u := by
      intro u hu
      exact (ready q hq u (by dsimp [a] at hu; linarith)).1
    have hmem := B.full_forward q a hstart hray ((A.test q).workingAnchor + extra + 3)
      (by dsimp [a]; linarith)
    exact (real_mem_fullCoupledDomain_iff _ _ _).mp hmem
  have tail (q : ℕ) : N ≤ q + N := by omega
  have lead (q : ℕ) : (A.test (q + N)).workingAnchor + extra + 4 ≤
      (A.test (q + N)).workingAnchor + shift - back := by
    dsimp [shift, extra]
    linarith
  refine ⟨N, le_max_left _ _, {
    backstep_le := le_max_left _ _
    width := ⟨fun _ => D.uniform_forward_anchors.rateConstant,
      fun _ => D.uniform_forward_anchors.rateConstant_positive,
      fun q u hu => P.source.rate (q + N) p u hu, fun _ => le_max_right _ _⟩
    shift_le := hshift
    ordinary_start := ?_
    path_start := ?_
    room_start := ?_
    narrowing_start := ?_
    growth_start := ?_
    ready := ?_
    regular := ?_
    frontier_clean := ?_ }⟩
  · intro q
    change (A.test (q + N)).ordinary.start ≤ (A.test (q + N)).workingAnchor + shift - back
    exact (A.test (q + N)).backstep_room.trans (by linarith [P.request.backstep_nonnegative, lead q])
  · intro q
    change (A.test (q + N)).path.start ≤ (A.test (q + N)).workingAnchor + shift - back
    exact (A.test (q + N)).path_backstep.trans (by linarith [P.request.backstep_nonnegative, lead q])
  · intro q sign j
    change ((A.test (q + N)).geometry.room sign j).start <
      (A.test (q + N)).workingAnchor + shift - back
    rw [(A.test (q + N)).geometry.common_start]
    exact (A.test (q + N)).commonStart_lt_workingAnchor.trans_le (by linarith [lead q])
  · intro q
    change (B.narrowing (q + N)).geometry.commonStart < (A.test (q + N)).workingAnchor + shift - back
    exact (narrow (q + N) (tail q)).trans_le (by linarith [lead q])
  · intro q
    change (A.test (q + N)).geometry.commonStart + g.backstep ≤
      (A.test (q + N)).workingAnchor + shift - back
    rw [(A.test (q + N)).geometry_backstep]
    dsimp [shift, extra]
    linarith [P.request.backstep_nonnegative, le_max_right 0 width]
  · intro q u hu
    change (A.test (q + N)).workingAnchor + shift - back - 1 ≤ u at hu
    exact (ready (q + N) (tail q) u (by linarith [lead q])).2.1
  · intro q a ha
    change (A.test (q + N)).workingAnchor + shift - back ≤ a at ha
    exact hRegular (q + N) a fun u hu => (ready (q + N) (tail q) u (by linarith [lead q])).2.2
  · intro q a ha z hz
    change (A.test (q + N)).workingAnchor + shift - back ≤ a at ha
    refine hFrontier (q + N) a ?_ ?_ z hz
    · have h := hFloor _ (((le_max_right _ _).trans (le_max_right _ _)).trans (tail q))
      exact h.trans (by linarith [lead q])
    · have h := narrow (q + N) (tail q)
      linarith [lead q]

set_option maxHeartbeats 6000000 in
/-- The zero subtree is upgraded on an exact tail using the displayed
weighted precision. The clock and margin are independent of the selected
family's moduli and rate and gap thresholds. -/
theorem exists_working_upgrade_on_tail (P : TerminalWorkingPrefix D p ell) (hp : 0 < p.val)
    (exact : P.source.Exact)
    (certify : ∀ N : ℕ, D.uniform_forward_anchors.certified P.request
      (P.source.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)))
    (regime : PacketRegimeWitness C) (zero : CoupledSubtreeZero C p ell)
    (rules : ∀ i, FollowsFreeRules (P.source.family.test i).path)
    (precedingRules : P.source.family.PrecedingFreeRules p)
    {v : ℝ} (v0 : 0 ≤ v) (controlClock : ClockValuesAtMost P.coupling.control.far.threshold v)
    (boundsClock : ClockValuesAtMost P.coupling.coupled.bounds.threshold v)
    (innerClock : ∀ h, ClockValuesAtMost (P.coupling.control.inner_proxies h).far.threshold v)
    (innerOffset : ∀ h, (P.coupling.control.inner_proxies h).offset = 0)
    {e acoef σ₀ ε₀ : ℝ} (he : 0 < e) (angles : ∀ i j, j < p → e ≤ (P.source.family.test i).geometry.epsilon j)
    (hacoef : 0 < acoef) (coeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child)
    (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ P.coupling.coupled.sourcePrecision)
    (hε : ∑ j, P.coupling.control.epsilon j ≤ ε₀) (absorbWeight : Bool := false) :
    let rate := D.uniform_forward_anchors.rateConstant
    ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (B : CoupledProxyFamily Q.coupling.coupled)
      (U : PrecedingTransitionUpgrade Q.coupling.coupled B),
      WorkingPrefixTail P Q N ∧ ProxyNarrowingControls B ∧
      B.comparison = outerComparisonFactor m P.coupling.control.sideWeight absorbWeight ∧
      weightedUpgradeRate m σ₀ e B.comparison 6 acoef (∑ r, ∑ l, |F.coefficient r l|) ε₀ ≤ U.precision ∧
      U.anchorMargin ≤ selectedUpgradeMargin v P.request.backstep P.request.safeIntervalLength rate p.val ∧
      ClockValuesAtMost (⟨B.far.threshold.comparisons ++ U.far.threshold.comparisons⟩ : RateThreshold m)
        (selectedUpgradeClock v P.request.safeIntervalLength rate p.val) := by
  dsimp only
  let rate := D.uniform_forward_anchors.rateConstant
  let step := rate * Real.log 3 + |P.request.safeIntervalLength|
  let K := max v (coupledGrowthClockBound v step p.val)
  let width := max (coupledGrowthWidth 0 step p.val) 1
  let back := max P.request.backstep (P.request.safeIntervalLength + rate * Real.log 4 + 1)
  let shift := back + (max 0 K + max 0 width + 4)
  have ratePos : 0 < rate := D.uniform_forward_anchors.rateConstant_positive
  obtain ⟨B, g, narrowing, comparison, prelim, proxyClock, growthClock, growthWidth⟩ :=
    exists_working_proxy_and_growth P hp zero v0 controlClock boundsClock innerClock innerOffset absorbWeight
  obtain ⟨first, gapSpeed⟩ := exists_relativeGapSpeed_on_tail regime P.source.family rules P.source.forward
  obtain ⟨N, after, window⟩ := exists_working_shift_window_after P B g first
    proxyClock growthClock growthWidth
  let index (i : ℕ) := i + N
  let cofinal := tendsto_add_atTop_nat N
  let S := P.source.reindexCofinal index cofinal
  let G := probeCoupledReindex P.coupling.coupled index
  let base := probeControlReindex P.coupling.control index
  let B₀ := terminalProxyOnMembers B index
  let g₀ := terminalProxyGrowthOnMembers g index
  have ruleTail : S.family.PrecedingFreeRules p := fun i => precedingRules (index i)
  have speedTail : GapSpeedBelow S.family 6 0 := by
    obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le after
    intro i j hj u past f gap
    have rel : i + N = (i + extra) + first := by omega
    dsimp only [S, SelectedHistoryFamily.reindexCofinal, ControlledPacketTests.reindex, index] at past f gap ⊢
    rw [rel] at past f gap ⊢
    exact gapSpeed (i + extra) j hj u past f gap
  have inputClock : ClockValuesAtMost base.far.threshold K := controlClock.mono (le_max_left _ _)
  have proxyClock₀ : ClockValuesAtMost B₀.far.threshold K := proxyClock
  have decay₀ : PreliminaryCoupledDecay G B₀ := fun i => prelim (index i)
  obtain ⟨U, precision, margin, clock⟩ := precedingUpgrade_of_shift_window_clockWithin
    base B₀ g₀ (back := back) (shift := shift) window inputClock proxyClock₀ decay₀ ruleTail ratePos
    S.rate he (fun i j hj => angles (index i) j hj) (by norm_num) speedTail hacoef coeff hσ₀ hσ hε
  have below : ∀ j ∈ P.request.retainedJoins, j < p := by
    intro j hj
    have req : (D.pathSupply.state (P.member 0).history).request = P.request := by
      rw [P.coupling.history 0, P.source.request 0]
    rw [← req] at hj
    exact (P.member 0).no_later_joins j hj
  obtain ⟨coupling, sameG, sameControl⟩ := exists_uniform_coupling_on_control
    S (P.source.reindexCofinal_exact index cofinal exact) G base below
  let Q : TerminalWorkingPrefix D p ell := ⟨P.request, S, coupling, P.window, certify N⟩
  have tail : WorkingPrefixTail P Q N := by
    refine ⟨rfl, HEq.rfl, ?_, congrArg (fun G => G.bounds.threshold) sameG⟩
    have same {G₁ G₂ : CoupledFamily S.family S.evaluation p ell}
        (Q₁ : CoupledQuantitativeControl G₁) (Q₂ : CoupledQuantitativeControl G₂)
        (hG : G₁ = G₂) (hQ : HEq Q₁ Q₂) : Q₁.far.threshold = Q₂.far.threshold := by
      cases hG
      exact congrArg (fun T => T.far.threshold) (eq_of_heq hQ)
    exact same coupling.control base sameG sameControl
  have narrowing₀ : ProxyNarrowingControls B₀ := by
    obtain ⟨modulus, C₀, polylog, buffer, hnarrow⟩ := narrowing
    exact ⟨modulus, C₀, polylog, buffer, fun i => hnarrow (index i)⟩
  have width0 : 0 ≤ rate * Real.log 3 + 1 := by
    have pos := mul_pos ratePos (Real.log_pos (by norm_num : (1 : ℝ) < 3))
    linarith
  have cap := clockValuesAtMost_append_same (proxyClock₀.mono (le_add_of_nonneg_right width0)) clock
  have result : ∃ (B' : CoupledProxyFamily G) (U' : PrecedingTransitionUpgrade G B'),
      ProxyNarrowingControls B' ∧
      B'.comparison = outerComparisonFactor m P.coupling.control.sideWeight absorbWeight ∧
      weightedUpgradeRate m σ₀ e B'.comparison 6 acoef (∑ r, ∑ l, |F.coefficient r l|) ε₀ ≤ U'.precision ∧
      U'.anchorMargin ≤ selectedUpgradeMargin v P.request.backstep P.request.safeIntervalLength rate p.val ∧
      ClockValuesAtMost (⟨B'.far.threshold.comparisons ++ U'.far.threshold.comparisons⟩ : RateThreshold m)
        (selectedUpgradeClock v P.request.safeIntervalLength rate p.val) := by
    refine ⟨B₀, U, narrowing₀, comparison, precision, margin.trans ?_, cap⟩
    change rate * Real.log 3 + 2 + (shift + g.backstep) ≤ rate * Real.log 3 + 2 + (shift + width)
    exact add_le_add_right (add_le_add_right growthWidth shift) _
  obtain ⟨B', U', nar, comp, prec, length, cap⟩ := sameG.symm ▸ result
  exact ⟨N, Q, B', U', tail, nar, comp, prec, length, cap⟩

/-- The selected prefix supplies a proxy with the inherited clock, and
proxy growth controlled by the depth, the fixed local window, and the
lower rate bound of the datum. -/
theorem exists_working_proxy_and_growth_withSidesAtComparison (P : TerminalWorkingPrefix D p ell) (hp : 0 < p.val)
    (zero : CoupledSubtreeZero C p ell) {v : ℝ} (v0 : 0 ≤ v)
    (controlClock : ClockValuesAtMost P.coupling.control.far.threshold v)
    (boundsClock : ClockValuesAtMost P.coupling.coupled.bounds.threshold v)
    (innerClock : ∀ h, ClockValuesAtMost (P.coupling.control.inner_proxies h).far.threshold v)
    (innerOffset : ∀ h, (P.coupling.control.inner_proxies h).offset = 0) (absorbWeight : Bool) :
    let step := D.uniform_forward_anchors.rateConstant * Real.log 3 + |P.request.safeIntervalLength|
    let K := max v (coupledGrowthClockBound v step p.val)
    ∃ (B : CoupledProxyFamily P.coupling.coupled) (g : CoupledProxyGrowth P.coupling.coupled B),
      ProxyNarrowingControls B ∧
      B.comparison = outerComparisonFactor m P.coupling.control.sideWeight absorbWeight ∧
      PreliminaryCoupledDecay P.coupling.coupled B ∧
      ClockValuesAtMost B.far.threshold K ∧ ClockValuesAtMost g.far.threshold K ∧
      g.backstep ≤ max (coupledGrowthWidth 0 step p.val) 1 ∧
      ∀ i, (B.narrowing i).geometry.sideWeight = (P.source.family.test i).geometry.sideWeight ∧
        (B.narrowing i).geometry.sidePower = (P.source.family.test i).geometry.sidePower := by
  dsimp only
  let G := P.coupling.coupled
  let Q := P.coupling.control
  let step := D.uniform_forward_anchors.rateConstant * Real.log 3 + |P.request.safeIntervalLength|
  let K := max v (coupledGrowthClockBound v step p.val)
  obtain ⟨env⟩ := Packages.separation_source_envelope_proof G Q
  obtain ⟨B, proxyClock, narrowing, _, comparison, sides⟩ := exists_controlled_coupled_proxy_family_explicit_clockWithin_withSidesAtComparison
    G Q env hp controlClock absorbWeight
  obtain ⟨raw, width, rawClock⟩ := exists_coupled_raw_growth_clockWithin G Q
    D.uniform_forward_anchors.rateConstant_positive P.source.rate v0 controlClock boundsClock innerClock innerOffset
  have proxyClock' : ClockValuesAtMost B.far.threshold K := proxyClock.mono (le_max_left _ _)
  have rawClock' : ClockValuesAtMost raw.threshold K := rawClock.mono (le_max_right _ _)
  obtain ⟨g, backstep, growClock⟩ := exists_coupled_proxy_growth_clockWithin G Q B raw hp proxyClock' rawClock'
  have prelim := Packages.separation_zero_subtree_preliminary_proof D D.pathSupply G P.coupling.selection Q B zero
  exact ⟨B, g, narrowing, comparison, prelim, proxyClock', growClock, backstep.trans_le (max_le_max_right _ width), sides⟩

set_option maxHeartbeats 6000000 in
theorem exists_working_proxy_and_growth_withSides (P : TerminalWorkingPrefix D p ell) (hp : 0 < p.val)
    (zero : CoupledSubtreeZero C p ell) {v : ℝ} (v0 : 0 ≤ v)
    (controlClock : ClockValuesAtMost P.coupling.control.far.threshold v)
    (boundsClock : ClockValuesAtMost P.coupling.coupled.bounds.threshold v)
    (innerClock : ∀ h, ClockValuesAtMost (P.coupling.control.inner_proxies h).far.threshold v)
    (innerOffset : ∀ h, (P.coupling.control.inner_proxies h).offset = 0) :
    let step := D.uniform_forward_anchors.rateConstant * Real.log 3 + |P.request.safeIntervalLength|
    let K := max v (coupledGrowthClockBound v step p.val)
    ∃ (B : CoupledProxyFamily P.coupling.coupled) (g : CoupledProxyGrowth P.coupling.coupled B),
      ProxyNarrowingControls B ∧
      B.comparison = (2 + |P.coupling.control.sideWeight| * (m : ℝ)) * (Real.exp 1 + 1) ∧
      PreliminaryCoupledDecay P.coupling.coupled B ∧
      ClockValuesAtMost B.far.threshold K ∧ ClockValuesAtMost g.far.threshold K ∧
      g.backstep ≤ max (coupledGrowthWidth 0 step p.val) 1 ∧
      ∀ i, (B.narrowing i).geometry.sideWeight = (P.source.family.test i).geometry.sideWeight ∧
        (B.narrowing i).geometry.sidePower = (P.source.family.test i).geometry.sidePower :=
  exists_working_proxy_and_growth_withSidesAtComparison P hp zero v0 controlClock boundsClock innerClock innerOffset false

/-- The zero subtree is upgraded on an exact tail using the displayed
weighted precision. The clock and margin are independent of the selected
family's moduli and rate and gap thresholds. -/
theorem exists_working_upgrade_on_tail_withSides (P : TerminalWorkingPrefix D p ell) (hp : 0 < p.val)
    (exact : P.source.Exact)
    (certify : ∀ N : ℕ, D.uniform_forward_anchors.certified P.request
      (P.source.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)))
    (regime : PacketRegimeWitness C) (zero : CoupledSubtreeZero C p ell)
    (rules : ∀ i, FollowsFreeRules (P.source.family.test i).path)
    (precedingRules : P.source.family.PrecedingFreeRules p)
    {v : ℝ} (v0 : 0 ≤ v) (controlClock : ClockValuesAtMost P.coupling.control.far.threshold v)
    (boundsClock : ClockValuesAtMost P.coupling.coupled.bounds.threshold v)
    (innerClock : ∀ h, ClockValuesAtMost (P.coupling.control.inner_proxies h).far.threshold v)
    (innerOffset : ∀ h, (P.coupling.control.inner_proxies h).offset = 0)
    {e acoef σ₀ ε₀ : ℝ} (he : 0 < e) (angles : ∀ i j, e ≤ (P.source.family.test i).geometry.epsilon j)
    (hacoef : 0 < acoef) (coeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child)
    (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ P.coupling.coupled.sourcePrecision)
    (hε : ∑ j, P.coupling.control.epsilon j ≤ ε₀) :
    let rate := D.uniform_forward_anchors.rateConstant
    ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (B : CoupledProxyFamily Q.coupling.coupled)
      (U : PrecedingTransitionUpgrade Q.coupling.coupled B),
      WorkingPrefixTail P Q N ∧ ProxyNarrowingControls B ∧
      B.comparison = (2 + |P.coupling.control.sideWeight| * (m : ℝ)) * (Real.exp 1 + 1) ∧
      weightedUpgradeRate m σ₀ e B.comparison 6 acoef (∑ r, ∑ l, |F.coefficient r l|) ε₀ ≤ U.precision ∧
      U.anchorMargin ≤ selectedUpgradeMargin v P.request.backstep P.request.safeIntervalLength rate p.val ∧
      ClockValuesAtMost (⟨B.far.threshold.comparisons ++ U.far.threshold.comparisons⟩ : RateThreshold m)
        (selectedUpgradeClock v P.request.safeIntervalLength rate p.val) ∧
      ∀ i, (B.narrowing i).geometry.sideWeight = (Q.source.family.test i).geometry.sideWeight ∧
        (B.narrowing i).geometry.sidePower = (Q.source.family.test i).geometry.sidePower := by
  dsimp only
  let rate := D.uniform_forward_anchors.rateConstant
  let step := rate * Real.log 3 + |P.request.safeIntervalLength|
  let K := max v (coupledGrowthClockBound v step p.val)
  let width := max (coupledGrowthWidth 0 step p.val) 1
  let back := max P.request.backstep (P.request.safeIntervalLength + rate * Real.log 4 + 1)
  let shift := back + (max 0 K + max 0 width + 4)
  have ratePos : 0 < rate := D.uniform_forward_anchors.rateConstant_positive
  obtain ⟨B, g, narrowing, comparison, prelim, proxyClock, growthClock, growthWidth, sides⟩ :=
    exists_working_proxy_and_growth_withSides P hp zero v0 controlClock boundsClock innerClock innerOffset
  obtain ⟨first, gapSpeed⟩ := exists_relativeGapSpeed_on_tail regime P.source.family rules P.source.forward
  obtain ⟨N, after, window⟩ := exists_working_shift_window_after P B g first
    proxyClock growthClock growthWidth
  let index (i : ℕ) := i + N
  let cofinal := tendsto_add_atTop_nat N
  let S := P.source.reindexCofinal index cofinal
  let G := probeCoupledReindex P.coupling.coupled index
  let base := probeControlReindex P.coupling.control index
  let B₀ := terminalProxyOnMembers B index
  let g₀ := terminalProxyGrowthOnMembers g index
  have ruleTail : S.family.PrecedingFreeRules p := fun i => precedingRules (index i)
  have speedTail : GapSpeedBelow S.family 6 0 := by
    obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le after
    intro i j hj u past f gap
    have rel : i + N = (i + extra) + first := by omega
    dsimp only [S, SelectedHistoryFamily.reindexCofinal, ControlledPacketTests.reindex, index] at past f gap ⊢
    rw [rel] at past f gap ⊢
    exact gapSpeed (i + extra) j hj u past f gap
  have inputClock : ClockValuesAtMost base.far.threshold K := controlClock.mono (le_max_left _ _)
  have proxyClock₀ : ClockValuesAtMost B₀.far.threshold K := proxyClock
  have decay₀ : PreliminaryCoupledDecay G B₀ := fun i => prelim (index i)
  obtain ⟨U, precision, margin, clock⟩ := precedingUpgrade_of_shift_window_clockWithin
    base B₀ g₀ (back := back) (shift := shift) window inputClock proxyClock₀ decay₀ ruleTail ratePos
    S.rate he (fun i j _ => angles (index i) j) (by norm_num) speedTail hacoef coeff hσ₀ hσ hε
  have below : ∀ j ∈ P.request.retainedJoins, j < p := by
    intro j hj
    have req : (D.pathSupply.state (P.member 0).history).request = P.request := by
      rw [P.coupling.history 0, P.source.request 0]
    rw [← req] at hj
    exact (P.member 0).no_later_joins j hj
  obtain ⟨coupling, sameG, sameControl⟩ := exists_uniform_coupling_on_control
    S (P.source.reindexCofinal_exact index cofinal exact) G base below
  let Q : TerminalWorkingPrefix D p ell := ⟨P.request, S, coupling, P.window, certify N⟩
  have tail : WorkingPrefixTail P Q N := by
    refine ⟨rfl, HEq.rfl, ?_, congrArg (fun G => G.bounds.threshold) sameG⟩
    have same {G₁ G₂ : CoupledFamily S.family S.evaluation p ell}
        (Q₁ : CoupledQuantitativeControl G₁) (Q₂ : CoupledQuantitativeControl G₂)
        (hG : G₁ = G₂) (hQ : HEq Q₁ Q₂) : Q₁.far.threshold = Q₂.far.threshold := by
      cases hG
      exact congrArg (fun T => T.far.threshold) (eq_of_heq hQ)
    exact same coupling.control base sameG sameControl
  have narrowing₀ : ProxyNarrowingControls B₀ := by
    obtain ⟨modulus, C₀, polylog, buffer, hnarrow⟩ := narrowing
    exact ⟨modulus, C₀, polylog, buffer, fun i => hnarrow (index i)⟩
  have width0 : 0 ≤ rate * Real.log 3 + 1 := by
    have pos := mul_pos ratePos (Real.log_pos (by norm_num : (1 : ℝ) < 3))
    linarith
  have cap := clockValuesAtMost_append_same (proxyClock₀.mono (le_add_of_nonneg_right width0)) clock
  have result : ∃ (B' : CoupledProxyFamily G) (U' : PrecedingTransitionUpgrade G B'),
      ProxyNarrowingControls B' ∧
      B'.comparison = (2 + |P.coupling.control.sideWeight| * (m : ℝ)) * (Real.exp 1 + 1) ∧
      weightedUpgradeRate m σ₀ e B'.comparison 6 acoef (∑ r, ∑ l, |F.coefficient r l|) ε₀ ≤ U'.precision ∧
      U'.anchorMargin ≤ selectedUpgradeMargin v P.request.backstep P.request.safeIntervalLength rate p.val ∧
      ClockValuesAtMost (⟨B'.far.threshold.comparisons ++ U'.far.threshold.comparisons⟩ : RateThreshold m)
        (selectedUpgradeClock v P.request.safeIntervalLength rate p.val) ∧
      ∀ i, (B'.narrowing i).geometry.sideWeight = (S.family.test i).geometry.sideWeight ∧
        (B'.narrowing i).geometry.sidePower = (S.family.test i).geometry.sidePower := by
    refine ⟨B₀, U, narrowing₀, comparison, precision, margin.trans ?_, cap, fun i => sides (index i)⟩
    change rate * Real.log 3 + 2 + (shift + g.backstep) ≤ rate * Real.log 3 + 2 + (shift + width)
    exact add_le_add_right (add_le_add_right growthWidth shift) _
  obtain ⟨B', U', nar, comp, prec, length, cap, sides'⟩ := sameG.symm ▸ result
  exact ⟨N, Q, B', U', tail, nar, comp, prec, length, cap, sides'⟩

#print axioms exists_working_upgrade_on_tail_withSides

#print axioms exists_working_upgrade_on_tail

end Hilbert16.CleanRoom
