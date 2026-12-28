import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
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
import Hilbert16.CleanRoom.Calculus.ReservedWindowMeasuredDonor
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The value read on the measured donor and its parent tail -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {p : Fin m} {ell : Space m} {R₀ : PacketRequest m n k b}

/-- At the measured sibling, the value reader starts with the original
certified family. Its numerical lead includes the advance to the
parent and the measured lead of the actual donor.
Source: `03-separation.tex:91–112,1236–1287,1335–1427`; `04-calculus.tex:504–532`. -/
theorem WorkingLabelRead.of_measuredTails
    {S : ControlledHistoryFamily D R₀} {c : ℝ} {hp : p.val + 1 < m}
    {P Q : TerminalWorkingPrefix D p ell} (U : WorkingChildUpgrade Q c)
    {P' T : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c)}
    {head M : ℕ} {advance delay weight power : ℝ}
    (started : CofinalRoomAdvance S P.source head advance)
    (continued : CofinalRoomAdvance P.source P'.source 0 delay)
    (parentTail : WorkingPrefixTail P Q M) (donorTail : WorkingPrefixTail P' T M)
    (donor : ∀ q, (U.upgrade q).contourHistory = T.source.history q ∧
      (U.upgrade q).contourLevel = ⟨p.val + 1, hp⟩ ∧
      (U.upgrade q).selected.geometry.sideWeight = (P'.source.family.test (q + M)).geometry.sideWeight ∧
      (U.upgrade q).selected.geometry.sidePower = (P'.source.family.test (q + M)).geometry.sidePower)
    (numbers : EarlierUpgradeNumbers) (paid : numbers.PaysWorking U)
    (side : ∀ q, (P'.source.family.test q).geometry.sideWeight + 3 ≤ weight)
    (sidePower : ∀ q, power ≤ (P'.source.family.test q).geometry.sidePower) :
    Nonempty (WorkingLabelRead S p ell c hp (advance + numbers.clock) (numbers.angle / 2)
      weight power numbers.precision) := by
  obtain ⟨precision, angle, clock⟩ := paid
  apply WorkingLabelRead.of_selected_tails U started continued ?_ donorTail donor
    (add_le_add_right (show max U.lead (clockValue U.far) ≤ numbers.clock from
      (max_comm _ _).trans_le clock) advance)
    (div_le_div_of_nonneg_right angle zero_le_two) side sidePower precision
  simpa only [Nat.add_zero] using parentTail

/-- At the answered zero sibling the measured tails give a local value
reader on the original seed, with positive measured angle and precision.
Source: `03-separation.tex:91–112,1236–1287,1335–1427`; `04-calculus.tex:504–532`. -/
theorem WorkingLabelRead.of_answeredZeroChild_on_rates
    {S : ControlledHistoryFamily D R₀} {c : ℝ} {hp : p.val + 1 < m}
    (P : TerminalWorkingPrefix D p ell)
    (donor : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    {head : ℕ} {advance weight power : ℝ}
    (started : CofinalRoomAdvance S P.source head advance)
    (step : CalculationStep P.source donor.source)
    (room : ∀ i sign j, ((donor.source.family.test i).geometry.room sign j).domain ⊆
      ((P.source.family.test i).geometry.room sign j).domain)
    (parentExact : P.source.Exact)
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
    (innerOffset : ∀ h, (donor.coupling.control.inner_proxies h).offset = 0)
    (side : ∀ q, (donor.source.family.test q).geometry.sideWeight + 3 ≤ weight)
    (sidePower : ∀ q, power ≤ (donor.source.family.test q).geometry.sidePower) :
    ∃ numbers : EarlierUpgradeNumbers,
      Nonempty (WorkingLabelRead S p ell c hp (advance + numbers.clock) (numbers.angle / 2)
        weight power numbers.precision) := by
  obtain ⟨_, _, continued⟩ := CofinalRoomAdvance.of_calculationStep step room
  obtain ⟨M, Q, U, T, numbers, parentTail, donorTail, paid, _, _, contour⟩ :=
    P.measure_answeredZeroChild_on_rates c hp donor step parentExact parentCert donorCert
      regime rules zero parentClock controlClock boundsClock innerClock innerOffset
  exact ⟨numbers, WorkingLabelRead.of_measuredTails U started continued parentTail donorTail contour
    numbers paid side sidePower⟩

/-- The same read when the parent threshold also lists a clock. -/
theorem WorkingLabelRead.of_answeredZeroChild
    {S : ControlledHistoryFamily D R₀} {c : ℝ} {hp : p.val + 1 < m}
    (P : TerminalWorkingPrefix D p ell)
    (donor : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    {head : ℕ} {advance weight power : ℝ}
    (started : CofinalRoomAdvance S P.source head advance)
    (step : CalculationStep P.source donor.source)
    (room : ∀ i sign j, ((donor.source.family.test i).geometry.room sign j).domain ⊆
      ((P.source.family.test i).geometry.room sign j).domain)
    (parentExact : P.source.Exact)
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
    (innerOffset : ∀ h, (donor.coupling.control.inner_proxies h).offset = 0)
    (side : ∀ q, (donor.source.family.test q).geometry.sideWeight + 3 ≤ weight)
    (sidePower : ∀ q, power ≤ (donor.source.family.test q).geometry.sidePower) :
    ∃ numbers : EarlierUpgradeNumbers,
      Nonempty (WorkingLabelRead S p ell c hp (advance + numbers.clock) (numbers.angle / 2)
        weight power numbers.precision) :=
  WorkingLabelRead.of_answeredZeroChild_on_rates P donor started step room parentExact parentCert donorCert
    regime rules zero parentClock controlClock boundsClock innerClock innerOffset side sidePower

#print axioms CofinalRoomAdvance.of_calculationStep
#print axioms WorkingLabelRead.of_measuredTails
#print axioms WorkingLabelRead.of_answeredZeroChild_on_rates
#print axioms WorkingLabelRead.of_answeredZeroChild

end Hilbert16.CleanRoom.Cleanup
