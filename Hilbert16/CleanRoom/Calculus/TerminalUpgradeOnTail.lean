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
import Hilbert16.CleanRoom.Calculus.TerminalEarlierFold
import Hilbert16.CleanRoom.Calculus.TerminalGapSpeed
import Hilbert16.CleanRoom.Calculus.TerminalGrowthGeometryClock
import Hilbert16.CleanRoom.Calculus.TerminalRawGrowthClock
import Hilbert16.CleanRoom.Calculus.TerminalRecouplingClock
import Hilbert16.CleanRoom.Calculus.TerminalShiftedUpgradeClock
import Hilbert16.CleanRoom.Calculus.TerminalTailShiftClock
import Hilbert16.CleanRoom.Calculus.TerminalWeightedInputs
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ProxyAnchorProduct.CouplingReindex
import Hilbert16.Separation.CoupledGrowthPropagation
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.ShiftedCopies
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The finite-margin upgrade of a selected zero subtree

The estimates are applied to a tail of the same selected histories.
Rate and gap conditions choose the tail, and the earlier ray and vertical
column use numerical lengths. Source: `03-separation.tex:91–112,901–1116,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Separation Hilbert16.RootTargets
open Hilbert16.PackageProofs.FirstLeafProbeFamilies
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

/-- The extra comparison with the rate floor uses the width of a single rectangle. -/
def selectedUpgradeClock (v safe rate : ℝ) (depth : ℕ) : ℝ :=
  max v (coupledGrowthClockBound v (rate * Real.log 3 + |safe|) depth) + (rate * Real.log 3 + 1)

/-- Move the safe column back by the width and shift required for this request. -/
def selectedUpgradeMargin (v backstep safe rate : ℝ) (depth : ℕ) : ℝ :=
  let step := rate * Real.log 3 + |safe|
  let K := max v (coupledGrowthClockBound v step depth)
  let width := max (coupledGrowthWidth 0 step depth) 1
  let back := max backstep (safe + rate * Real.log 4 + 1)
  let shift := back + (max 0 K + max 0 width + 4)
  rate * Real.log 3 + 2 + (shift + width)

set_option maxHeartbeats 6000000 in
/-- The zero subtree is upgraded on an exact tail using the displayed
weighted precision. The clock and margin are independent of the selected
family's moduli and rate and gap thresholds. -/
theorem exists_selected_upgrade_on_tail (P : UniformPrefixFamily D p ell) (hp : 0 < p.val)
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
    ∃ (N : ℕ) (Q : UniformPrefixFamily D p ell) (B : CoupledProxyFamily Q.coupling.coupled)
      (U : PrecedingTransitionUpgrade Q.coupling.coupled B),
      UniformPrefixTail P Q N ∧ ProxyNarrowingControls B ∧
      B.comparison = (2 + |P.coupling.control.sideWeight| * (m : ℝ)) * (Real.exp 1 + 1) ∧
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
    exists_selected_proxy_and_growth P hp zero v0 controlClock boundsClock innerClock innerOffset
  obtain ⟨first, gapSpeed⟩ := exists_relativeGapSpeed_on_tail regime P.source.family rules P.source.forward
  obtain ⟨N, after, window⟩ := exists_tail_shift_window_after P B g first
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
  obtain ⟨offset, bound⟩ := P.anchor_offset
  let Q : UniformPrefixFamily D p ell := ⟨P.request, S, coupling, P.window, P.clock,
    ⟨offset, fun i => bound (index i)⟩, certify N⟩
  have tail : UniformPrefixTail P Q N := by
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
        (selectedUpgradeClock v P.request.safeIntervalLength rate p.val) := by
    refine ⟨B₀, U, narrowing₀, comparison, precision, margin.trans ?_, cap⟩
    change rate * Real.log 3 + 2 + (shift + g.backstep) ≤ rate * Real.log 3 + 2 + (shift + width)
    exact add_le_add_right (add_le_add_right growthWidth shift) _
  obtain ⟨B', U', nar, comp, prec, length, cap⟩ := sameG.symm ▸ result
  exact ⟨N, Q, B', U', tail, nar, comp, prec, length, cap⟩

#print axioms exists_selected_upgrade_on_tail

end Hilbert16.CleanRoom
