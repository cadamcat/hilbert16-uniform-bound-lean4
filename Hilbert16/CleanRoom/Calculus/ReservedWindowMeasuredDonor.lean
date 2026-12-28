import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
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
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FiniteCalculation
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.ReservedWindowChild
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeOnTail
import Hilbert16.CleanRoom.Calculus.TerminalWorkingDonorRate
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.SubtreePrelim
/-! # The measured donor on the answered working cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation Filter Set Cleanup
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

/-- Measure a zero child's upgrade on the selected child of an actual
working parent. Its two cofinal tails and the geometry of the measured
contour refer to the same donor reply.
Source: `03-separation.tex:1065–1115,1240–1256,1335–1427`; `04-calculus.tex:40–77`. -/
theorem TerminalWorkingPrefix.measure_answeredZeroChild_on_rates
    (P : TerminalWorkingPrefix D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (donor : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (step : CalculationStep P.source donor.source) (parentExact : P.source.Exact)
    (parentCert : ∀ n : ℕ, D.uniform_forward_anchors.certified P.request
      (P.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)))
    (donorCert : ∀ n : ℕ, D.uniform_forward_anchors.certified donor.request
      (donor.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)))
    (regime : PacketRegimeWitness C) (rules : ∀ i, FollowsFreeRules (donor.source.family.test i).path)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    {parentBound donorBound : ℝ}
    (parentClock : ClockValuesAtMost P.coupling.control.far.threshold parentBound)
    (controlClock : ClockValuesAtMost donor.coupling.control.far.threshold donorBound)
    (boundsClock : ClockValuesAtMost donor.coupling.coupled.bounds.threshold donorBound)
    (innerClock : ∀ h, ClockValuesAtMost (donor.coupling.control.inner_proxies h).far.threshold donorBound)
    (innerOffset : ∀ h, (donor.coupling.control.inner_proxies h).offset = 0) :
    ∃ (M : ℕ) (Q : TerminalWorkingPrefix D p ell) (U : WorkingChildUpgrade Q c)
      (T : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c)) (numbers : EarlierUpgradeNumbers),
      WorkingPrefixTail P Q M ∧ WorkingPrefixTail donor T M ∧ numbers.PaysWorking U ∧
      numbers.angle = U.epsilon ∧ numbers.precision = U.precision ∧
      ∀ i, (U.upgrade i).contourHistory = T.source.history i ∧
        (U.upgrade i).contourLevel = ⟨p.val + 1, hp⟩ ∧
        (U.upgrade i).selected.geometry.sideWeight = (donor.source.family.test (i + M)).geometry.sideWeight ∧
        (U.upgrade i).selected.geometry.sidePower = (donor.source.family.test (i + M)).geometry.sidePower := by
  obtain ⟨shift, shift0, _, moved⟩ := step.moves
  obtain ⟨e, he, eLow⟩ := exists_pos_le_on (Set.finite_univ (α := Fin m))
    (donor.source.family.test 0).geometry.epsilon (fun j _ => (donor.source.family.test 0).geometry.epsilon_positive j)
  have angles i j : e ≤ (donor.source.family.test i).geometry.epsilon j := by
    rw [donor.source.controls.epsilon_fixed i j, ← donor.source.controls.epsilon_fixed 0 j]
    exact eLow j (Set.mem_univ _)
  obtain ⟨acoef, hacoef, coeff⟩ := exists_positive_coefficient_lower F.coefficient
  let v := max 0 donorBound
  have v0 : 0 ≤ v := le_max_left _ _
  have bound : donorBound ≤ v := le_max_right _ _
  have zero' : CoupledSubtreeZero C ⟨p.val + 1, hp⟩ (Function.update ell p c) :=
    ZeroTargets.coupledSubtreeZero_of_child_zero zero
  let extra := max 0 (selectedUpgradeClock v donor.request.safeIntervalLength
    D.uniform_forward_anchors.rateConstant (p.val + 1))
  obtain ⟨M, Q, U, T, parentTail, _, _, _, _, _, donorTail, read⟩ :=
    earlierUpgrade_on_workingCut_withSidesAndRate_after P c hp donor
      (N := 0) (fun i => by simpa only [Nat.add_zero] using (moved i).1)
      (fun i => by simpa only [Nat.add_zero] using (moved i).2.2.1)
      parentExact step.exactStates parentCert donorCert regime rules zero zero' v0 shift0
      (fun i => by simpa only [Nat.add_zero] using (moved i).2.1)
      parentClock (controlClock.mono bound) (boundsClock.mono bound)
      (fun h => (innerClock h).mono bound) innerOffset he angles hacoef coeff
      donor.coupling.coupled.sourcePrecision_positive le_rfl le_rfl (extra := extra)
      (le_max_left _ _) (Or.inr (le_max_right _ _))
  let numbers : EarlierUpgradeNumbers :=
    ⟨U.precision, U.epsilon, max (clockValue U.far) U.lead, U.precision_positive, U.epsilon_positive⟩
  exact ⟨M, Q, U, T, numbers, by simpa only [Nat.add_zero] using parentTail,
    donorTail, ⟨le_rfl, le_rfl, le_rfl⟩, rfl, rfl, read⟩

/-- The same measurement for parents whose thresholds also list a clock. -/
theorem TerminalWorkingPrefix.measure_answeredZeroChild_withGeometry
    (P : TerminalWorkingPrefix D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (donor : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (step : CalculationStep P.source donor.source) (parentExact : P.source.Exact)
    (parentCert : ∀ n : ℕ, D.uniform_forward_anchors.certified P.request
      (P.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)))
    (donorCert : ∀ n : ℕ, D.uniform_forward_anchors.certified donor.request
      (donor.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)))
    (regime : PacketRegimeWitness C) (rules : ∀ i, FollowsFreeRules (donor.source.family.test i).path)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (listed : ∃ t ∈ P.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    {parentBound donorBound : ℝ}
    (parentClock : ClockValuesAtMost P.coupling.control.far.threshold parentBound)
    (controlClock : ClockValuesAtMost donor.coupling.control.far.threshold donorBound)
    (boundsClock : ClockValuesAtMost donor.coupling.coupled.bounds.threshold donorBound)
    (innerClock : ∀ h, ClockValuesAtMost (donor.coupling.control.inner_proxies h).far.threshold donorBound)
    (innerOffset : ∀ h, (donor.coupling.control.inner_proxies h).offset = 0) :
    ∃ (M : ℕ) (Q : TerminalWorkingPrefix D p ell) (U : WorkingChildUpgrade Q c)
      (T : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c)) (numbers : EarlierUpgradeNumbers),
      WorkingPrefixTail P Q M ∧ WorkingPrefixTail donor T M ∧ numbers.PaysWorking U ∧
      numbers.angle = U.epsilon ∧ numbers.precision = U.precision ∧
      ∀ i, (U.upgrade i).contourHistory = T.source.history i ∧
        (U.upgrade i).contourLevel = ⟨p.val + 1, hp⟩ ∧
        (U.upgrade i).selected.geometry.sideWeight = (donor.source.family.test (i + M)).geometry.sideWeight ∧
        (U.upgrade i).selected.geometry.sidePower = (donor.source.family.test (i + M)).geometry.sidePower :=
  P.measure_answeredZeroChild_on_rates c hp donor step parentExact parentCert donorCert regime rules zero
    parentClock controlClock boundsClock innerClock innerOffset

/-- Measure a zero child's upgrade on the selected child of an actual
working parent. The measured numbers and the two cofinal tails refer
to the same donor reply.
Source: `03-separation.tex:1065–1115,1240–1256,1335–1427`; `04-calculus.tex:40–77`. -/
theorem TerminalWorkingPrefix.measure_answeredZeroChild
    (P : TerminalWorkingPrefix D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (donor : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (step : CalculationStep P.source donor.source) (parentExact : P.source.Exact)
    (parentCert : ∀ n : ℕ, D.uniform_forward_anchors.certified P.request
      (P.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)))
    (donorCert : ∀ n : ℕ, D.uniform_forward_anchors.certified donor.request
      (donor.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)))
    (regime : PacketRegimeWitness C) (rules : ∀ i, FollowsFreeRules (donor.source.family.test i).path)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (listed : ∃ t ∈ P.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    {parentBound donorBound : ℝ}
    (parentClock : ClockValuesAtMost P.coupling.control.far.threshold parentBound)
    (controlClock : ClockValuesAtMost donor.coupling.control.far.threshold donorBound)
    (boundsClock : ClockValuesAtMost donor.coupling.coupled.bounds.threshold donorBound)
    (innerClock : ∀ h, ClockValuesAtMost (donor.coupling.control.inner_proxies h).far.threshold donorBound)
    (innerOffset : ∀ h, (donor.coupling.control.inner_proxies h).offset = 0) :
    ∃ (M : ℕ) (Q : TerminalWorkingPrefix D p ell) (U : WorkingChildUpgrade Q c)
      (T : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c)) (numbers : EarlierUpgradeNumbers),
      WorkingPrefixTail P Q M ∧ WorkingPrefixTail donor T M ∧ numbers.PaysWorking U ∧
      numbers.angle = U.epsilon ∧ numbers.precision = U.precision ∧
      ∀ i, (U.upgrade i).contourHistory = T.source.history i ∧
        (U.upgrade i).contourLevel = ⟨p.val + 1, hp⟩ := by
  obtain ⟨M, Q, U, T, numbers, parentTail, donorTail, paid, angle, precision, read⟩ :=
    P.measure_answeredZeroChild_withGeometry c hp donor step parentExact parentCert donorCert
      regime rules zero listed parentClock controlClock boundsClock innerClock innerOffset
  exact ⟨M, Q, U, T, numbers, parentTail, donorTail, paid, angle, precision,
    fun i => ⟨(read i).1, (read i).2.1⟩⟩

#print axioms TerminalWorkingPrefix.measure_answeredZeroChild_on_rates
#print axioms TerminalWorkingPrefix.measure_answeredZeroChild_withGeometry
#print axioms TerminalWorkingPrefix.measure_answeredZeroChild

end Hilbert16.CleanRoom
