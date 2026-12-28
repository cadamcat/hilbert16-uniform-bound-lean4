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
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedRatios
import Hilbert16.CleanRoom.Calculus.AngularMeasuredShiftedUpgrade
import Hilbert16.CleanRoom.Calculus.AngularWorkingEarlierGain
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberSpeedPremise
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.TerminalGapSpeed
import Hilbert16.CleanRoom.Calculus.TerminalGrowthGeometryClock
import Hilbert16.CleanRoom.Calculus.TerminalOuterShapeClock
import Hilbert16.CleanRoom.Calculus.TerminalRawGrowthClock
import Hilbert16.CleanRoom.Calculus.TerminalRecouplingClock
import Hilbert16.CleanRoom.Calculus.TerminalTailShiftClock
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeOnTail
import Hilbert16.CleanRoom.Calculus.TerminalWeightedAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ProxyAnchorProduct.CouplingReindex
import Hilbert16.Separation.CoupledGrowthPropagation
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.ShiftedCopies
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The measured upgrade on a selected working tail

Reindexing the selected prefix preserves its source terms and the
measured rate on each term. The upgrade therefore uses the same fixed
clock and margin on the reindexed family.
Source: 03-separation.tex:321–500,799–930,1335–1427.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Separation Hilbert16.RootTargets
open Hilbert16.PackageProofs.FirstLeafProbeFamilies
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

set_option maxHeartbeats 6000000 in
/-- The selected working tail keeps the measured gluing floor. -/
theorem exists_working_measured_upgrade_on_tail (P : TerminalWorkingPrefix D p ell) (hp : 0 < p.val)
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
    (hσ₀ : 0 < σ₀) (hσ1 : σ₀ ≤ 1) (joinPaid : PrecedingJoinSourceFloor P.coupling.coupled σ₀)
    (hε : ∑ j, P.coupling.control.epsilon j ≤ ε₀) :
    let rate := D.uniform_forward_anchors.rateConstant
    ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (B : CoupledProxyFamily Q.coupling.coupled)
      (U : PrecedingTransitionUpgrade Q.coupling.coupled B),
      WorkingPrefixTail P Q N ∧ ProxyNarrowingControls B ∧
      B.comparison = 3 * (Real.exp 1 + 1) ∧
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
    exists_working_proxy_and_growth_withSidesAtComparison P hp zero v0 controlClock boundsClock innerClock innerOffset true
  obtain ⟨first, gapSpeed⟩ := exists_relativeGapSpeed_on_tail regime P.source.family rules P.source.forward
  let older := σ₀ / P.coupling.coupled.sourcePrecision ^ 2
  have older0 : 0 < older := div_pos hσ₀ (pow_pos P.coupling.coupled.sourcePrecision_positive _)
  obtain ⟨firstGain, gapGain⟩ := exists_earlier_seam_gain_on_tail P.source.family P.source.forward older0
  obtain ⟨N, after, window⟩ := exists_working_shift_window_after P B g (max first firstGain)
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
    obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le ((le_max_left first firstGain).trans after)
    intro i j hj u past f gap
    have rel : i + N = (i + extra) + first := by omega
    dsimp only [S, SelectedHistoryFamily.reindexCofinal, ControlledPacketTests.reindex, index] at past f gap ⊢
    rw [rel] at past f gap ⊢
    exact gapSpeed (i + extra) j hj u past f gap
  have inputClock : ClockValuesAtMost base.far.threshold K := controlClock.mono (le_max_left _ _)
  have proxyClock₀ : ClockValuesAtMost B₀.far.threshold K := proxyClock
  have decay₀ : PreliminaryCoupledDecay G B₀ := fun i => prelim (index i)
  have joinTail : PrecedingJoinSourceFloor G σ₀ := fun i => joinPaid (index i)
  have pay : σ₀ ≤ older * G.sourcePrecision ^ 2 := by
    change σ₀ ≤ (σ₀ / P.coupling.coupled.sourcePrecision ^ 2) * P.coupling.coupled.sourcePrecision ^ 2
    rw [div_mul_cancel₀ _ (pow_ne_zero _ P.coupling.coupled.sourcePrecision_positive.ne')]
  have gainTail : ∀ i (j r : Fin m) (u : ℝ), j < r → (S.family.test i).geometry.commonStart < u →
      (S.family.test i).path.referenceLog r u ≤ (S.family.test i).path.referenceLog j u →
      older ≤ Real.exp (((S.family.test i).path.referenceLog j u -
        (S.family.test i).path.referenceLog r u) / 2) := by
    obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le ((le_max_right first firstGain).trans after)
    intro i j r u earlier past _
    have rel : i + N = (i + extra) + firstGain := by omega
    dsimp only [S, SelectedHistoryFamily.reindexCofinal, ControlledPacketTests.reindex, index] at past ⊢
    rw [rel] at past ⊢
    exact gapGain (i + extra) j r u earlier past.le
  obtain ⟨U, precision, margin, clock⟩ := precedingUpgrade_of_measured_shift_window_clockWithin
    base B₀ g₀ (back := back) (shift := shift) window inputClock proxyClock₀ decay₀ ruleTail ratePos
    S.rate he (fun i j h => angles (index i) j h) (by norm_num) speedTail hacoef coeff hσ₀ hσ1 joinTail older0 gainTail (joinTail.withGain pay older0.le) hε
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
      B'.comparison = 3 * (Real.exp 1 + 1) ∧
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

#print axioms exists_working_measured_upgrade_on_tail

end Hilbert16.CleanRoom
