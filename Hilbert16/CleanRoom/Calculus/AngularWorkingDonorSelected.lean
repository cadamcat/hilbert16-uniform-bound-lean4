import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixRate
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.TerminalDonorOnTail
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeOnTail
import Hilbert16.CleanRoom.Calculus.TerminalWorkingDonor
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The common lead of an earlier-child upgrade -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation Filter Set
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

open private clockValue_le_of_bound from Hilbert16.CleanRoom.Calculus.TerminalDonorOnTail

set_option maxHeartbeats 6000000 in
/-- Transport the selected donor upgrade to the exact tail of the parent. -/
theorem earlierUpgrade_on_workingCut_of_selectedUpgrade_after (P : TerminalWorkingPrefix D p ell) (c : ℝ)
    (hp : p.val + 1 < m) (P' : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    {N : ℕ} (same : ∀ i, SamePacketPath (P.source.family.test (i + N)) (P'.source.family.test i))
    (lifts : ∀ i, (P'.source.evaluation i).lift = (P.source.evaluation (i + N)).lift)
    (exact : P.source.Exact)
    (certP : ∀ n : ℕ, D.uniform_forward_anchors.certified P.request
      (P.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)))
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    {vOld v shift : ℝ} (shift0 : 0 ≤ shift)
    (anchor : ∀ i, (P'.source.family.test i).workingAnchor = (P.source.family.test (i + N)).workingAnchor + shift)
    (parentClock : ClockValuesAtMost P.coupling.control.far.threshold vOld)
    {e acoef σ₀ ε₀ : ℝ} (angles : ∀ i j, j ≤ p → e ≤ (P'.source.family.test i).geometry.epsilon j)
    (donorEstimate : ∃ (M : ℕ) (T : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
      (B : CoupledProxyFamily T.coupling.coupled) (U : PrecedingTransitionUpgrade T.coupling.coupled B),
      WorkingPrefixTail P' T M ∧ ProxyNarrowingControls B ∧
      B.comparison = 3 * (Real.exp 1 + 1) ∧
      weightedUpgradeRate m σ₀ e B.comparison 6 acoef (∑ r, ∑ l, |F.coefficient r l|) ε₀ ≤ U.precision ∧
      U.anchorMargin ≤ selectedUpgradeMargin v P'.request.backstep P'.request.safeIntervalLength
        D.uniform_forward_anchors.rateConstant (p.val + 1) ∧
      ClockValuesAtMost (⟨B.far.threshold.comparisons ++ U.far.threshold.comparisons⟩ : RateThreshold m)
        (selectedUpgradeClock v P'.request.safeIntervalLength D.uniform_forward_anchors.rateConstant (p.val + 1)) ∧
      ∀ i, (B.narrowing i).geometry.sideWeight = (T.source.family.test i).geometry.sideWeight ∧
        (B.narrowing i).geometry.sidePower = (T.source.family.test i).geometry.sidePower)
    {extra : ℝ} (extra0 : 0 ≤ extra)
    (clockOrAdvance : (∃ t ∈ P.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∨
      selectedUpgradeClock v P'.request.safeIntervalLength D.uniform_forward_anchors.rateConstant (p.val + 1) ≤ extra) :
    let V := max 0 (max vOld (selectedUpgradeClock v P'.request.safeIntervalLength
      D.uniform_forward_anchors.rateConstant (p.val + 1) + 4))
    let lead := shift + selectedUpgradeMargin v P'.request.backstep P'.request.safeIntervalLength
      D.uniform_forward_anchors.rateConstant (p.val + 1) + 4 + extra
    let comparison := 3 * (Real.exp 1 + 1)
    ∃ (M : ℕ) (Q : TerminalWorkingPrefix D p ell) (U : WorkingChildUpgrade Q c)
      (T : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c)),
      WorkingPrefixTail P Q (M + N) ∧ Q.coupling.coupled.sourcePrecision = P.coupling.coupled.sourcePrecision ∧
      (∀ i sign, (Q.coupling.coupled.packet i sign).joinPrecision =
        (P.coupling.coupled.packet (i + (M + N)) sign).joinPrecision) ∧
      clockValue U.far ≤ V ∧ U.lead ≤ lead ∧ e ≤ U.epsilon ∧
      weightedUpgradeRate m σ₀ e comparison 6 acoef (∑ r, ∑ l, |F.coefficient r l|) ε₀ ≤ U.precision ∧
      WorkingPrefixTail P' T M ∧ ∀ q,
        (U.upgrade q).contourHistory = T.source.history q ∧ (U.upgrade q).contourLevel = ⟨p.val + 1, hp⟩ ∧
        (U.upgrade q).selected.geometry.sideWeight = (P'.source.family.test (q + M)).geometry.sideWeight ∧
        (U.upgrade q).selected.geometry.sidePower = (P'.source.family.test (q + M)).geometry.sidePower := by
  dsimp only
  let rate := D.uniform_forward_anchors.rateConstant
  let V := max 0 (max vOld (selectedUpgradeClock v P'.request.safeIntervalLength rate (p.val + 1) + 4))
  obtain ⟨M, T, B, upgrade, tailT, controls, comparison, precision, length, clock, sides⟩ := donorEstimate
  obtain ⟨Q, request, source, control, bounds, parentRate, parentJoin⟩ := P.exists_on_cofinal_withJoinRate exact
    (fun i => i + (M + N)) (tendsto_add_atTop_nat (M + N)) (certP (M + N))
  have tailQ : WorkingPrefixTail P Q (M + N) := ⟨request, source, control, bounds⟩
  have path i : SamePacketPath (Q.source.family.test i) (T.source.family.test i) := by
    have pathT := tailT.testField (fun t => t.path) i
    have pathQ := tailQ.testField (fun t => t.path) i
    rcases same (i + M) with ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    rw [Nat.add_assoc] at h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨by rw [pathQ, pathT]; exact h₁, by rw [pathQ, pathT]; exact h₂,
      by rw [pathQ, pathT]; exact h₃, by rw [pathQ, pathT]; exact h₄,
      by rw [pathQ, pathT]; exact h₅, by
        rw [tailQ.testField (fun t => t.ordinary.value), tailT.testField (fun t => t.ordinary.value)]
        exact h₆⟩
  have lift i : (T.source.evaluation i).lift = (Q.source.evaluation i).lift := by
    rw [tailT.lift, tailQ.lift, ← Nat.add_assoc]
    exact lifts (i + M)
  have anchorT i : (T.source.family.test i).workingAnchor = (Q.source.family.test i).workingAnchor + shift := by
    rw [tailT.testField (fun t => t.workingAnchor), tailQ.testField (fun t => t.workingAnchor), ← Nat.add_assoc]
    exact anchor (i + M)
  have enoughQ : (∃ t ∈ Q.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∨
      selectedUpgradeClock v P'.request.safeIntervalLength rate (p.val + 1) ≤ extra := by
    rcases Q with ⟨R, S, coupling, window, certified⟩
    have req := tailQ.request
    dsimp only at req
    subst R
    have src := eq_of_heq tailQ.source
    dsimp only at src
    subst S
    exact clockOrAdvance
  obtain ⟨U, samePrecision, boundsU, lead, eps, donor⟩ := exists_working_upgrade_transport_withAdvanceAtPrefix Q c hp T path lift
    B controls upgrade shift0 anchorT (control.symm ▸ parentClock) clock extra0 enoughQ zero
  have num : max vOld (selectedUpgradeClock v P'.request.safeIntervalLength rate (p.val + 1) + 4) ≤ V :=
    le_max_right _ _
  refine ⟨M, Q, U, T, tailQ, parentRate, parentJoin, clockValue_le_of_bound (le_max_left _ _) (boundsU.mono num), ?_, ?_, ?_, tailT, ?_⟩
  · rw [lead]
    linarith
  · rw [eps]
    apply Finset.le_inf'
    intro j hj
    rw [← T.source.controls.epsilon_fixed 0 j, tailT.testField (fun t => t.geometry.epsilon j)]
    exact angles _ _ (Finset.mem_Iic.mp hj)
  · rwa [← comparison, samePrecision]
  · intro q
    obtain ⟨history, level, weight, power⟩ := donor q
    refine ⟨history, level, weight.trans ?_, power.trans ?_⟩
    · exact (sides q).1.trans (tailT.testField (fun t => t.geometry.sideWeight) q)
    · exact (sides q).2.trans (tailT.testField (fun t => t.geometry.sidePower) q)

#print axioms earlierUpgrade_on_workingCut_of_selectedUpgrade_after

end Hilbert16.CleanRoom
