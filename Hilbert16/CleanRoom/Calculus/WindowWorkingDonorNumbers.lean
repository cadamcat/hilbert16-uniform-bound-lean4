import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.NumberEarlierUpgrades
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.NumberStepComparison
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedScalarLaterPrecision
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeOnTail
import Hilbert16.CleanRoom.Calculus.TerminalWorkingDonorRate
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.WindowWorkingChildRate
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.SubtreePrelim
/-! # The rates and rooms of the selected working-cut donor

The earlier upgrades choose the angle of the child. Its served answer
then fixes the rates, the side weight and the comparison lead. An actual
family passes to cofinal tails for the paired room comparisons.
Source: 03-separation.tex:91–112,1236–1264,1335–1392;
04-calculus.tex:504–532. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.windowTrackedHistories service regime within)

set_option maxHeartbeats 6500000 in
/-- The selected donor pays both the earlier child's estimate and the
room comparison needed to read the child at cofinal input points. -/
theorem exists_window_working_donor_at_numbers_atPower (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (answer : P.answers.Answer) (p : Fin m) (ell : Space m) (c : ℝ) (hp : p.val + 1 < m)
    (O₁ : OrdinaryRoom n b) (requestAngle : ℝ) (requestAnglePos : 0 < requestAngle)
    (side : ℝ) (eps cap : Fin m → ℝ)
    (eps0 : ∀ j, 0 < eps j) (cap0 : ∀ j, 0 < cap j)
    (keptEps : ∀ j ∈ (P.answers.working answer).retainedJoins, eps j ≤ (P.answers.working answer).maximumJoinEpsilon j)
    (δ : ℝ) (δ0 : 0 < δ)
    (gap : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → c < t →
      t < max 0 (childBudget c) + 1 → c + δ ≤ t)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (old : ℝ) (old0 : 0 ≤ old) {σ : ℝ} (σ0 : 0 < σ)
    (prior : ∀ t ∈ earlierChildSet C p ell c, EarlierUpgradeNumbers)
    (prepare : ∀ ε : ℝ, 0 < ε → P.answers.PreciseLaterAt answer
      (childRequestAt C (P.answers.working answer) p ell c requestAngle requestAnglePos) eps
        (fun j => min (cap j) ε))
    (windowService : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    let D := (H).datum regime later targets probes order coherence
    let R := P.answers.working answer
    ∃ (numbers : EarlierUpgradeNumbers) (shift weight : ℝ), 0 ≤ shift ∧
      ∀ P₀ : TerminalWorkingPrefix D p ell, P₀.request = R → P₀.source.Exact →
        σ ≤ P₀.coupling.coupled.sourcePrecision → (∀ i j, (P₀.source.family.test i).geometry.epsilon j = eps j) →
        (∀ i, (P₀.source.family.test i).geometry.sideWeight ≤ side) →
        ClockValuesAtMost P₀.coupling.control.far.threshold old →
        ClockValuesAtMost P₀.coupling.coupled.bounds.threshold old →
        ClockValuesAtMost P₀.source.family.threshold 0 →
        (∃ t ∈ P₀.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) →
        ∀ U : WorkingEarlierUpgrades P₀ c,
        (∀ t (ht : t ∈ earlierChildSet C p ell c), (prior t ht).PaysWorking (U t ht)) →
        ∀ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
          WindowTrackedPath V near P₀.source.family strip box → box ⊆ O₁.larger →
          WindowTrackedFamily V near growth P₀.source.family P₀.source.evaluation →
        ∀ power : ℝ, 2 < power → power ≤ V.power →
          (∀ i, power ≤ (P₀.source.family.test i).geometry.sidePower) →
        ∃ (N M : ℕ) (Q : TerminalWorkingPrefix D p ell)
          (donor T : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
          (U' : WorkingChildUpgrade Q c),
          WorkingPrefixTail P₀ Q (M + N) ∧ WorkingPrefixTail donor T M ∧
          Q.coupling.coupled.sourcePrecision = P₀.coupling.coupled.sourcePrecision ∧ numbers.PaysWorking U' ∧
          CofinalRoomAdvance P₀.source donor.source N shift ∧
          ∀ i, (U'.upgrade i).contourHistory = T.source.history i ∧ p < (U'.upgrade i).contourLevel ∧
            (U'.upgrade i).selected.geometry.sideWeight = weight ∧
            power ≤ (U'.upgrade i).selected.geometry.sidePower := by
  dsimp only
  let D := (H).datum regime later targets probes order coherence
  let R := P.answers.working answer
  obtain ⟨ε, κ, earlier, ε0, κ0, earlier0, pays⟩ :=
    exists_working_child_controls_before (D := D) c prior
  obtain ⟨answer', shift, weight, σChild, shift0, _, _, σChild0, _, step⟩ :=
    exists_window_working_child_on_precise_answer_atPower (within := within) later targets probes order coherence
      answer p ell c hp O₁ requestAngle requestAnglePos side eps cap eps0 cap0 keptEps
      ε κ ε0 κ0 δ δ0 gap old earlier earlier earlier0 σ0 (prepare ε ε0) windowService backgrounds
  let W := P.answers.working answer'
  let v := workingChildClockBound old 0 0 earlier
  let clockBound := max 0 (max old (selectedUpgradeClock v W.safeIntervalLength
    D.uniform_forward_anchors.rateConstant (p.val + 1) + 4))
  let leadBound := shift + selectedUpgradeMargin v W.backstep W.safeIntervalLength
    D.uniform_forward_anchors.rateConstant (p.val + 1) + 4
  let clock := max clockBound leadBound
  let angles' j := if j ∈ R.retainedJoins then eps j
    else min (min (W.maximumJoinEpsilon j) (eps j / 2)) (min (cap j) ε)
  have positiveAngle (j : Fin m) : 0 < angles' j := by
    dsimp [angles']
    split
    · exact eps0 j
    · exact lt_min (lt_min (W.maximumJoinEpsilon_positive j) (half_pos (eps0 j))) (lt_min (cap0 j) ε0)
  obtain ⟨e, he, eLow⟩ := exists_pos_le_on (Set.finite_univ (α := Fin m)) angles' (fun j _ => positiveAngle j)
  obtain ⟨acoef, hacoef, coeff⟩ := exists_positive_coefficient_lower F.coefficient
  let sumAngles := ∑ j, angles' j
  let sumCoefficients := ∑ r, ∑ l, |F.coefficient r l|
  let precision := weightedUpgradeRate m σChild e (weightComparison m weight) 6 acoef sumCoefficients sumAngles
  have precision0 : 0 < precision :=
    weightedUpgradeRate_pos m σChild0 he (weightComparison_pos m weight) hacoef
      (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.sum_nonneg fun j _ => (positiveAngle j).le)
  have v0 : 0 ≤ v := le_trans (le_max_right old 0) (le_max_left _ _)
  let numbers : EarlierUpgradeNumbers := ⟨precision, e, clock, precision0, he⟩
  refine ⟨numbers, shift, weight, shift0, ?_⟩
  intro P₀ req oldExact σLow angles sideBound parentClock boundsClock familyClock listed U receipts strip box
    tracked boxFit held power powerLow powerHigh powers
  obtain ⟨small, smallκ, clocks⟩ := pays U receipts
  have oldClocks t ht : ClockValuesAtMost (U t ht).far earlier :=
    fun e member clock => (le_clockValue member clock).trans ((le_max_left _ _).trans (clocks t ht))
  have leads t ht : (U t ht).lead ≤ earlier := (le_max_right _ _).trans (clocks t ht)
  obtain ⟨N, S, coupling, window, exact', cert, _, same, proxyClock, packetClock, inner,
    actualAngles, actualWeight, controlWeight, _, sourceLower, actualPower, _, _, tracked', held', rooms⟩ :=
    step P₀ req oldExact σLow angles sideBound parentClock boundsClock familyClock U oldClocks leads small smallκ
      strip box tracked boxFit held power powerLow powerHigh powers
  let donor : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c) :=
    ⟨W, S, coupling, window, cert⟩
  have parentCert (n : ℕ) : D.uniform_forward_anchors.certified P₀.request
      (P₀.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)) :=
    ⟨answer, req.symm, held.reindex (fun i => i + n)⟩
  have donorCert (n : ℕ) : D.uniform_forward_anchors.certified donor.request
      (donor.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)) :=
    ⟨answer', rfl, held'.reindex (fun i => i + n)⟩
  have freeRules i : FollowsFreeRules (S.family.test i).path := (tracked'.explicit i).tuned.follows
  have donorAngles i j : e ≤ (S.family.test i).geometry.epsilon j :=
    (eLow j (Set.mem_univ _)).trans_eq (actualAngles i j).symm
  have capSum : ∑ j, coupling.control.epsilon j ≤ sumAngles := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← coupling.control.epsilon_fixed 0 j]
    exact (actualAngles 0 j).le
  have zero' : CoupledSubtreeZero C ⟨p.val + 1, hp⟩ (Function.update ell p c) :=
    ZeroTargets.coupledSubtreeZero_of_child_zero zero
  obtain ⟨M, Q, upgrade, T, tail, parentRate, bounds, lead, angle, rate, donorTail, control⟩ :=
    earlierUpgrade_on_workingCut_withSidesAndRate P₀ c hp donor
      (fun i => (same i).1) (fun i => (same i).2.2) oldExact exact' parentCert donorCert regime
      freeRules zero zero' v0 shift0 (fun i => (same i).2.1) listed
      parentClock proxyClock packetClock (fun j => (inner j).1)
      (fun j => (inner j).2) he donorAngles hacoef coeff σChild0 sourceLower capSum
  have donorWeight : donor.coupling.control.sideWeight = weight := controlWeight
  have fixedPrecision : precision ≤ upgrade.precision := by
    simpa only [precision, weightComparison, donorWeight, sumCoefficients] using rate
  have advance : CofinalRoomAdvance P₀.source donor.source N shift :=
    ⟨fun i => (same i).1, fun i => (same i).2.2, fun i => (same i).2.1, rooms⟩
  refine ⟨N, M, Q, donor, T, upgrade, tail, donorTail, parentRate, ⟨fixedPrecision, angle, max_le (bounds.trans (le_max_left _ _)) (lead.trans (le_max_right _ _))⟩, advance, fun i => ?_⟩
  obtain ⟨history, level, weightRead, powerRead⟩ := control i
  refine ⟨history, by rw [level]; exact Nat.lt_succ_self p.val, weightRead.trans (actualWeight (i + M)), ?_⟩
  rw [powerRead, actualPower]

#print axioms exists_window_working_donor_at_numbers_atPower

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
