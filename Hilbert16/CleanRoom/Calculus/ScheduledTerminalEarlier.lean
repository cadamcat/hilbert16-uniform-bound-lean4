import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PreparedTerminalPrefixCut
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalChild
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalEdge
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalRead
import Hilbert16.CleanRoom.Calculus.ScheduledWindowContinuation
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalOuterShapeClock
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeOnTail
import Hilbert16.CleanRoom.Calculus.TerminalWorkingDonor
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.SubtreePrelim
/-! # A common clock for the earlier children on a scheduled strip

Order the finitely many smaller children by their exponents. Each
child pays the clock and the distance of all its predecessors and
returns its comparison on a cofinal tail. Both bounds precede the
selection of the incoming family.
Source: `03-separation.tex:91–112,142–172,1065–1116,1211–1255,1335–1354`,
`04-calculus.tex:34–77,223–241,505–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}
  {P : ScheduledScalarData V.carrier C growth}
  {p : Fin m} {ell : Space m} {a : P.Answer}

set_option maxHeartbeats 4200000 in
theorem scheduledEarlierAt (hp : p.val + 1 < m)
    (joins : (P.working a).retainedJoins = Finset.univ.filter (· < p))
    (tails : TrackedCertificatesOnTails V near D growth)
    (children : ∀ c ∈ earlierChildSet C p ell (ell p),
      ScheduledPhaseSelection P a (childRequestAt C (P.working a) p ell c 1 one_pos))
    (fixed : ∀ c hc, FixedWindowAdvance V near D P (children c hc).answer)
    (zero : ∀ c ∈ earlierChildSet C p ell (ell p),
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (old : ℝ) :
    ∃ bound : ℝ, 0 ≤ bound ∧
      ∀ Q : TerminalWorkingPrefix D p ell, TerminalPrefixAt V near growth (P.working a) old Q →
      ∃ (N : ℕ) (T : TerminalWorkingPrefix D p ell) (U : WorkingEarlierUpgrades T (ell p)),
        WorkingPrefixTail Q T N ∧ TerminalPrefixAt V near growth (P.working a) old T ∧
        ∀ c (hc : c ∈ earlierChildSet C p ell (ell p)), max (clockValue (U c hc).far) (U c hc).lead ≤ bound := by
  apply PreparedTerminalSuccessors.earlierFoldOn _ (fun h tail => TerminalPrefixAt.tail h tail)
  intro c hc earlier earlier0
  obtain ⟨shift, shift0, step⟩ := (children c hc).childStrip hp joins tails (fixed c hc) old earlier earlier0
  let W := P.working (children c hc).answer
  let v := workingChildClockBound old 0 0 earlier
  let rate := D.uniform_forward_anchors.rateConstant
  let clock := max 0 (max old (selectedUpgradeClock v W.safeIntervalLength rate (p.val + 1) + 4))
  let lead := shift + selectedUpgradeMargin v W.backstep W.safeIntervalLength rate (p.val + 1) + 4
  have v0 : 0 ≤ v := (le_max_right old 0).trans (le_max_left _ _)
  refine ⟨max clock lead, fun Q state U paid => ?_⟩
  obtain ⟨J, donor, next, inner, move, _⟩ := step Q state U paid (fun _ => 1) (fun _ => one_pos)
  let S := donor.source
  obtain ⟨e, he, eLow⟩ := exists_pos_le_on (Set.finite_univ (α := Fin m)) S.controls.epsilon
    (fun j _ => S.controls.epsilon_positive j)
  have angles i j : e ≤ (S.family.test i).geometry.epsilon j := by
    rw [S.controls.epsilon_fixed i j]
    exact eLow j (Set.mem_univ _)
  obtain ⟨acoef, hacoef, coeff⟩ := exists_positive_coefficient_lower F.coefficient
  have vanishes : CoupledSubtreeZero C ⟨p.val + 1, hp⟩ (Function.update ell p c) :=
    ZeroTargets.coupledSubtreeZero_of_child_zero (zero c hc)
  obtain ⟨N, T, upgrade, tail, bounds, leadBound, _, _⟩ :=
    earlierUpgrade_on_workingCut Q c hp donor move.path move.lift state.ready.exact next.ready.exact
      (tails _ Q.certified state.ready.tracked) (tails _ donor.certified next.ready.tracked)
      D.regime S.family.free_rules (zero c hc) vanishes v0 shift0 move.anchor state.listed state.control
      next.control next.packet (fun j => (inner j).1) (fun j => (inner j).2) he (fun i j _ => angles i j)
      hacoef coeff donor.coupling.coupled.sourcePrecision_positive le_rfl le_rfl
  rw [next.request] at bounds leadBound
  exact ⟨N + J, T, upgrade, tail, max_le_max bounds leadBound⟩

#print axioms scheduledEarlierAt

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
