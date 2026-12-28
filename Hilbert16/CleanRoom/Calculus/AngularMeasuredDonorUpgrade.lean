import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedRatios
import Hilbert16.CleanRoom.Calculus.AngularMeasuredWorkingUpgrade
import Hilbert16.CleanRoom.Calculus.AngularRectangleMeasuredCosts
import Hilbert16.CleanRoom.Calculus.AngularWorkingDonorSelected
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.TerminalDonorOnTail
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeOnTail
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.UniformFamilies
/-! # A measured earlier-child estimate on the selected parent

Transport the child's weighted estimate to the parent with the same
path, mark and clock. Source: 03-separation.tex:1065–1136,1335–1427.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation Filter Set
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

/-- Read the selected donor with a fixed measured floor at its gluing sources. -/
theorem earlierUpgrade_on_workingCut_withJoinRates (P : TerminalWorkingPrefix D p ell) (c : ℝ)
    (hp : p.val + 1 < m) (P' : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    {N : ℕ} (same : ∀ i, SamePacketPath (P.source.family.test (i + N)) (P'.source.family.test i))
    (lifts : ∀ i, (P'.source.evaluation i).lift = (P.source.evaluation (i + N)).lift)
    (exact : P.source.Exact) (exact' : P'.source.Exact)
    (certP : ∀ n : ℕ, D.uniform_forward_anchors.certified P.request
      (P.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)))
    (certP' : ∀ n : ℕ, D.uniform_forward_anchors.certified P'.request
      (P'.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)))
    (regime : PacketRegimeWitness C) (rules : ∀ i, FollowsFreeRules (P'.source.family.test i).path)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (coupledZero : CoupledSubtreeZero C ⟨p.val + 1, hp⟩ (Function.update ell p c))
    {vOld v shift : ℝ} (v0 : 0 ≤ v) (shift0 : 0 ≤ shift)
    (anchor : ∀ i, (P'.source.family.test i).workingAnchor = (P.source.family.test (i + N)).workingAnchor + shift)
    (listed : ∃ t ∈ P.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (parentClock : ClockValuesAtMost P.coupling.control.far.threshold vOld)
    (controlClock : ClockValuesAtMost P'.coupling.control.far.threshold v)
    (boundsClock : ClockValuesAtMost P'.coupling.coupled.bounds.threshold v)
    (innerClock : ∀ h, ClockValuesAtMost (P'.coupling.control.inner_proxies h).far.threshold v)
    (innerOffset : ∀ h, (P'.coupling.control.inner_proxies h).offset = 0)
    {e acoef σ₀ ε₀ : ℝ} (he : 0 < e) (angles : ∀ i j, j ≤ p → e ≤ (P'.source.family.test i).geometry.epsilon j)
    (hacoef : 0 < acoef) (coeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child)
    (hσ₀ : 0 < σ₀) (hσ1 : σ₀ ≤ 1) (joinPaid : PrecedingJoinSourceFloor P'.coupling.coupled σ₀)
    (hε : ∑ j, P'.coupling.control.epsilon j ≤ ε₀) :
    let V := max 0 (max vOld (selectedUpgradeClock v P'.request.safeIntervalLength
      D.uniform_forward_anchors.rateConstant (p.val + 1) + 4))
    let lead := shift + selectedUpgradeMargin v P'.request.backstep P'.request.safeIntervalLength
      D.uniform_forward_anchors.rateConstant (p.val + 1) + 4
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
  simpa only [add_zero] using earlierUpgrade_on_workingCut_of_selectedUpgrade_after P c hp P' same lifts
    exact certP zero shift0 anchor parentClock angles
    (exists_working_measured_upgrade_on_tail P' (Nat.succ_pos p.val) exact' certP' regime coupledZero rules
      (precedingFreeRules_of_follows rules) v0 controlClock boundsClock innerClock innerOffset
      he (fun i j hj => angles i j (Nat.le_of_lt_succ hj)) hacoef coeff hσ₀ hσ1 joinPaid hε) (extra := 0) le_rfl (Or.inl listed)

/-- The original-source and seam charges also bound the gluing sources. -/
theorem earlierUpgrade_on_workingCut_withMeasuredRates (P : TerminalWorkingPrefix D p ell) (c : ℝ)
    (hp : p.val + 1 < m) (P' : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    {N : ℕ} (same : ∀ i, SamePacketPath (P.source.family.test (i + N)) (P'.source.family.test i))
    (lifts : ∀ i, (P'.source.evaluation i).lift = (P.source.evaluation (i + N)).lift)
    (exact : P.source.Exact) (exact' : P'.source.Exact)
    (certP : ∀ n : ℕ, D.uniform_forward_anchors.certified P.request
      (P.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)))
    (certP' : ∀ n : ℕ, D.uniform_forward_anchors.certified P'.request
      (P'.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)))
    (regime : PacketRegimeWitness C) (rules : ∀ i, FollowsFreeRules (P'.source.family.test i).path)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (coupledZero : CoupledSubtreeZero C ⟨p.val + 1, hp⟩ (Function.update ell p c))
    {vOld v shift : ℝ} (v0 : 0 ≤ v) (shift0 : 0 ≤ shift)
    (anchor : ∀ i, (P'.source.family.test i).workingAnchor = (P.source.family.test (i + N)).workingAnchor + shift)
    (listed : ∃ t ∈ P.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (parentClock : ClockValuesAtMost P.coupling.control.far.threshold vOld)
    (controlClock : ClockValuesAtMost P'.coupling.control.far.threshold v)
    (boundsClock : ClockValuesAtMost P'.coupling.coupled.bounds.threshold v)
    (innerClock : ∀ h, ClockValuesAtMost (P'.coupling.control.inner_proxies h).far.threshold v)
    (innerOffset : ∀ h, (P'.coupling.control.inner_proxies h).offset = 0)
    {e acoef σ₀ ε₀ : ℝ} (he : 0 < e) (angles : ∀ i j, j ≤ p → e ≤ (P'.source.family.test i).geometry.epsilon j)
    (hacoef : 0 < acoef) (coeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child)
    (hσ₀ : 0 < σ₀) (hσ1 : σ₀ ≤ 1) (bounded : BoundedCriticalSourceFloor P'.coupling.coupled σ₀)
    (_rectangle : ∀ i sign (hP : 0 < (⟨p.val + 1, hp⟩ : Fin m).val) q z,
      ((P'.coupling.coupled.packet i sign).source q).value z ≠ 0 →
      CriticalRectangleSource P'.coupling.coupled hP i sign q z →
      σ₀ ≤ ((P'.coupling.coupled.packet i sign).source q).precision *
        ((P'.coupling.coupled.packet i sign).source q).costLower)
    (hε : ∑ j, P'.coupling.control.epsilon j ≤ ε₀) :
    let V := max 0 (max vOld (selectedUpgradeClock v P'.request.safeIntervalLength
      D.uniform_forward_anchors.rateConstant (p.val + 1) + 4))
    let lead := shift + selectedUpgradeMargin v P'.request.backstep P'.request.safeIntervalLength
      D.uniform_forward_anchors.rateConstant (p.val + 1) + 4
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
        (U.upgrade q).selected.geometry.sidePower = (P'.source.family.test (q + M)).geometry.sidePower :=
  earlierUpgrade_on_workingCut_withJoinRates P c hp P' same lifts exact exact' certP certP' regime rules
    zero coupledZero v0 shift0 anchor listed parentClock controlClock boundsClock innerClock innerOffset
    he angles hacoef coeff hσ₀ hσ1 (fun i sign hp q z active => bounded.joinSourceFloor i sign q z active (previousLevel _ hp)) hε

#print axioms earlierUpgrade_on_workingCut_withJoinRates
#print axioms earlierUpgrade_on_workingCut_withMeasuredRates

end Hilbert16.CleanRoom
