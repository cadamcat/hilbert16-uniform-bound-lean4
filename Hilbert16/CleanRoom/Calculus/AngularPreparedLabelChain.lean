import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.Calculus.AngularPreparedNumericChild
import Hilbert16.CleanRoom.Calculus.AngularPreparedNumericClass
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.NumberEarlierUpgrades
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.NumberStepComparison
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalTrackedAdvance
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeOnTail
import Hilbert16.CleanRoom.Calculus.TerminalWorkingDonorRate
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.WindowWorkingAdvanceNumbers
import Hilbert16.CleanRoom.Calculus.WindowWorkingPrefixNumbers
import Hilbert16.CleanRoom.Calculus.WindowWorkingPrefixPath
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.SubtreePrelim
/-! # The finite coefficient chain of the prepared answers

The lower precision, side weight and lead are chosen by the finite
ordered upgrades. After these choices the admitted reference follows
the same physical working cuts on a cofinal tail.
Source: 03-separation.tex:91–112,1236–1287,1335–1392;
04-calculus.tex:42–77,95–158,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}

open private cast_preserves_coupling_numbers from Hilbert16.CleanRoom.Calculus.WindowWorkingAdvanceNumbers

set_option maxHeartbeats 6500000 in
/-- The selected donor pays both the earlier child's estimate and the
room comparison needed to read the child at cofinal input points. -/
theorem exists_preparedWorkingDonorAtRate
    (P : PreparedScalarAnswers V.carrier C growth)
    (chooseNext : P.PaysPreciseSuccessors D near) (certify : P.CertifiesTracked D near) (regime : PacketRegimeWitness C)
    (answer : P.Answer) (p : Fin m) (ell : Space m) (c : ℝ) (hp : p.val + 1 < m)
    (O₁ : OrdinaryRoom n b) (requestAngle : ℝ) (requestAnglePos : 0 < requestAngle)
    (side : ℝ) (eps cap : Fin m → ℝ)
    (eps0 : ∀ j, 0 < eps j) (cap0 : ∀ j, 0 < cap j)
    (keptEps : ∀ j ∈ (P.working answer).retainedJoins, eps j ≤ (P.working answer).maximumJoinEpsilon j)
    (δ : ℝ) (δ0 : 0 < δ)
    (gap : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → c < t →
      t < max 0 (childBudget c) + 1 → c + δ ≤ t)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (old : ℝ) (old0 : 0 ≤ old) {σ : ℝ} (σ0 : 0 < σ)
    (prior : ∀ t ∈ earlierChildSet C p ell c, EarlierUpgradeNumbers)
    (prepare : ∀ ε : ℝ, 0 < ε → P.PreciseLaterAt answer
      (childRequestAt C (P.working answer) p ell c requestAngle requestAnglePos) eps
        (fun j => min (cap j) ε)) :
    let R := P.working answer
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
  let R := P.working answer
  obtain ⟨ε, κ, earlier, ε0, κ0, earlier0, pays⟩ :=
    exists_working_child_controls_before (D := D) c prior
  obtain ⟨answer', shift, weight, σChild, shift0, _, _, σChild0, _, step⟩ :=
    exists_preparedWorkingChildAtRate P chooseNext certify
      answer p ell c hp O₁ requestAngle requestAnglePos side eps cap eps0 cap0 keptEps
      ε κ ε0 κ0 δ δ0 gap old earlier earlier earlier0 σ0 (prepare ε ε0)
  let W := P.working answer'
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
    (certify P₀.request _).mpr ⟨answer, req.symm, held.reindex (fun i => i + n)⟩
  have donorCert (n : ℕ) : D.uniform_forward_anchors.certified donor.request
      (donor.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)) :=
    (certify donor.request _).mpr ⟨answer', rfl, held'.reindex (fun i => i + n)⟩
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

set_option maxHeartbeats 6500000 in
/-- Serve every earlier child of the given target on one cofinal tail. -/
theorem exists_preparedWorkingEarlierAtRate
    (P : PreparedScalarAnswers V.carrier C growth)
    (chooseNext : P.PaysPreciseSuccessors D near) (certify : P.CertifiesTracked D near) (regime : PacketRegimeWitness C)
    (answer : P.Answer) (p : Fin m) (ell : Space m) (hp : p.val + 1 < m) (target : ℝ)
    (O : OrdinaryRoom n b) (clock : ℝ) (clock0 : 0 ≤ clock)
    (side power σ : ℝ) (powerLow : 2 < power) (powerHigh : power ≤ V.power) (σ0 : 0 < σ)
    (eps cap : Fin m → ℝ) (eps0 : ∀ j, 0 < eps j) (cap0 : ∀ j, 0 < cap j)
    (keptEps : ∀ j ∈ (P.working answer).retainedJoins, eps j ≤ (P.working answer).maximumJoinEpsilon j)
    (zero : ∀ c ∈ earlierChildSet C p ell target, ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (prepare : ∀ c ∈ earlierChildSet C p ell target, ∀ ε : ℝ, 0 < ε →
      P.PreciseLaterAt answer (childRequestAt C (P.working answer) p ell c 1 one_pos)
        eps (fun j => min (cap j) ε)) :
    let R := P.working answer
    ∃ number : ∀ c ∈ earlierChildSet C p ell target, EarlierUpgradeNumbers,
      ∀ P₀ : TerminalWorkingPrefix D p ell,
        WindowWorkingPrefixWithNumbers V near growth O R clock side power σ eps P₀ →
        ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (U : WorkingEarlierUpgrades Q target),
          WorkingPrefixTail P₀ Q N ∧ WindowWorkingPrefixWithNumbers V near growth O R clock side power σ eps Q ∧
          ∀ c (hc : c ∈ earlierChildSet C p ell target), (number c hc).PaysWorking (U c hc) := by
  dsimp only
  let R := P.working answer
  let ready : TerminalWorkingPrefix D p ell → Prop :=
    WindowWorkingPrefixWithNumbers V near growth O R clock side power σ eps
  have prepareEarlier c (hc : c ∈ earlierChildSet C p ell target)
      (prior : ∀ t ∈ earlierChildSet C p ell c, EarlierUpgradeNumbers) :
      ∃ numbers : EarlierUpgradeNumbers, ∀ P₀ : TerminalWorkingPrefix D p ell, ready P₀ →
        ∀ U : WorkingEarlierUpgrades P₀ c,
          (∀ t (ht : t ∈ earlierChildSet C p ell c), (prior t ht).PaysWorking (U t ht)) →
          ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (up : WorkingChildUpgrade Q c),
            WorkingPrefixTail P₀ Q N ∧ ready Q ∧ numbers.PaysWorking up := by
    obtain ⟨δ, δ0, gap⟩ := childGapAt (C := C) p ell c
    obtain ⟨numbers, _, _, _, build⟩ := exists_preparedWorkingDonorAtRate P chooseNext certify regime answer p ell c hp O 1 one_pos side eps cap eps0 cap0 keptEps δ δ0 gap
      (zero c hc) clock clock0 σ0 prior (prepare c hc)
    refine ⟨numbers, fun P₀ hP U hU => ?_⟩
    obtain ⟨strip, box, tracked, contains⟩ := hP.strips
    obtain ⟨N, M, Q, _, _, up, tail, _, rate, paid, _, _⟩ := build P₀ hP.request hP.exact hP.precision_bound
      hP.fixed_angles hP.side_bound hP.control_clock hP.packet_clock hP.family_clock hP.listed U hU
      strip box tracked contains hP.marked power powerLow powerHigh hP.power_bound
    exact ⟨M + N, Q, up, tail, hP.on_tail tail rate, paid⟩
  exact exists_working_earlierUpgrades_with_numbers target ready prepareEarlier

set_option maxHeartbeats 6500000 in
/-- Advance to the prescribed coefficient after the ordered earlier-child upgrades. -/
theorem exists_preparedWorkingAdvanceAtRate
    (P : PreparedScalarAnswers V.carrier C growth)
    (chooseNext : P.PaysPreciseSuccessors D near) (certify : P.CertifiesTracked D near) (regime : PacketRegimeWitness C)
    (answer : P.Answer) (p : Fin m) (ell : Space m) (hp : p.val + 1 < m)
    (O : OrdinaryRoom n b) (clock : ℝ) (clock0 : 0 ≤ clock)
    (side power σ : ℝ) (powerLow : 2 < power) (powerHigh : power ≤ V.power) (σ0 : 0 < σ)
    (eps cap : Fin m → ℝ) (eps0 : ∀ j, 0 < eps j) (cap0 : ∀ j, 0 < cap j)
    (keptEps : ∀ j ∈ (P.working answer).retainedJoins, eps j ≤ (P.working answer).maximumJoinEpsilon j)
    (zero : ∀ c ∈ earlierChildSet C p ell (ell p), ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (prepare : ∀ c, (c = ell p ∨ c ∈ earlierChildSet C p ell (ell p)) → ∀ ε : ℝ, 0 < ε →
      P.PreciseLaterAt answer (childRequestAt C (P.working answer) p ell c 1 one_pos)
        eps (fun j => min (cap j) ε)) :
    let R := P.working answer
    let nextBand : Fin m := ⟨p.val + 1, hp⟩
    let nextPower := power
    ∃ (next : P.Answer) (shift nextClock weight rate : ℝ) (angles : Fin m → ℝ),
      0 ≤ shift ∧ 0 ≤ nextClock ∧ 0 < rate ∧ (∀ j, 0 < angles j) ∧
      (P.working next).retainedJoins = insert p R.retainedJoins ∧
      (P.working next).ordinary.larger ⊆ R.ordinary.larger ∧
      (∀ j, angles j ≤ (P.working next).maximumJoinEpsilon j) ∧
      ∀ P₀ : TerminalWorkingPrefix D p ell,
        WindowWorkingPrefixWithNumbers V near growth O R clock side power σ eps P₀ →
        ∃ (N : ℕ) (Q : TerminalWorkingPrefix D nextBand ell),
          WindowWorkingPrefixWithNumbers V near growth O (P.working next) nextClock
            weight nextPower rate angles Q ∧ CofinalRoomAdvance P₀.source Q.source N shift := by
  dsimp only
  let R := P.working answer
  obtain ⟨earlierNumbers, earlierStep⟩ :=
    exists_preparedWorkingEarlierAtRate P chooseNext certify regime answer p ell hp (ell p)
      O clock clock0 side power σ powerLow powerHigh σ0 eps cap eps0 cap0 keptEps zero
      (fun c hc => prepare c (Or.inr hc))
  obtain ⟨ε, κ, earlier, ε0, κ0, earlier0, pays⟩ :=
    exists_working_child_controls_before (D := D) (ell p) earlierNumbers
  obtain ⟨δ, δ0, gap⟩ := childGapAt (C := C) p ell (ell p)
  obtain ⟨next, shift, weight, rate, shift0, refines, joins, rate0, capFits, serve⟩ :=
    exists_preparedWorkingChildAtRate P chooseNext certify
      answer p ell (ell p) hp O 1 one_pos side eps cap eps0 cap0 keptEps ε κ ε0 κ0 δ δ0 gap
      clock earlier earlier earlier0 σ0 (prepare (ell p) (Or.inl rfl) ε ε0)
  let W := P.working next
  let nextClock := workingChildClockBound clock 0 0 earlier
  let angles' j := if j ∈ R.retainedJoins then eps j
    else min (min (W.maximumJoinEpsilon j) (eps j / 2)) (min (cap j) ε)
  have nextClock0 : 0 ≤ nextClock := clock0.trans ((le_max_left _ _).trans (le_max_left _ _))
  have angle0 (j : Fin m) : 0 < angles' j := by
    dsimp [angles']
    split
    · exact eps0 j
    · exact lt_min (lt_min (W.maximumJoinEpsilon_positive j) (half_pos (eps0 j))) (lt_min (cap0 j) ε0)
  have room : W.ordinary.larger ⊆ R.ordinary.larger := refines.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨next, shift, nextClock, weight, rate, angles', shift0, nextClock0, rate0, angle0, joins, room, capFits, ?_⟩
  intro P₀ state
  obtain ⟨N, S, U, tail, hS, hU⟩ := earlierStep P₀ state
  obtain ⟨small, smallκ, clocks⟩ := pays U hU
  obtain ⟨strip, box, tracked, contains⟩ := hS.strips
  have oldClocks c hc : ClockValuesAtMost (U c hc).far earlier :=
    fun e member clock => (le_clockValue member clock).trans ((le_max_left _ _).trans (clocks c hc))
  have leads c hc : (U c hc).lead ≤ earlier := (le_max_right _ _).trans (clocks c hc)
  obtain ⟨M, T, coupling, window, exact', cert, listedClock, after, controlClock, packetClock, _, angles,
    actualWeight, _, _, rateBound, powerEq, ownClock, _, narrowTracked, narrowHeld, rooms⟩ :=
    serve S hS.request hS.exact hS.precision_bound hS.fixed_angles hS.side_bound
      hS.control_clock hS.packet_clock hS.family_clock U oldClocks leads small smallκ
      strip box tracked contains hS.marked power powerLow powerHigh hS.power_bound
  have sameEll : Function.update ell p (ell p) = ell := Function.update_eq_self _ _
  let coupling' : UniformCoupling (D := D) T (⟨p.val + 1, hp⟩ : Fin m) ell := sameEll ▸ coupling
  let Q : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ ell := ⟨W, T, coupling', window, cert⟩
  have numeric := cast_preserves_coupling_numbers sameEll coupling controlClock packetClock rateBound
  have reached : WindowWorkingPrefixWithNumbers V near growth O W nextClock weight power rate angles' Q :=
    ⟨rfl, exact', listedClock, numeric.1, numeric.2.1, ownClock, narrowHeld,
      ⟨strip.reindex (fun i => i + M), box, narrowTracked, contains⟩,
      angles, fun i => (actualWeight i).le, fun i => (powerEq i).ge, numeric.2.2⟩
  have step : CofinalRoomAdvance S.source Q.source M shift :=
    ⟨fun i => (after i).1, fun i => (after i).2.2, fun i => (after i).2.1, rooms⟩
  have parent : CofinalRoomAdvance P₀.source S.source N 0 := by
    simpa only [Nat.add_zero] using (CofinalRoomAdvance.refl P₀.source).on_working_prefix_tail tail
  refine ⟨M + N, Q, reached, ?_⟩
  simpa only [zero_add] using parent.trans step

set_option maxHeartbeats 6500000 in
/-- Select the numerical estimate at one negative child after the given prefix. -/
theorem exists_preparedWorkingNegativeAtPrefix
    (P : PreparedScalarAnswers V.carrier C growth)
    (chooseNext : P.PaysPreciseSuccessors D near) (certify : P.CertifiesTracked D near) (regime : PacketRegimeWitness C)
    (answer : P.Answer) (p : Fin m) (ν : Retest.FlagExponent m) (hp : p.val + 1 < m)
    (c : ℝ) (O : OrdinaryRoom n b) (advance clock : ℝ) (clock0 : 0 ≤ clock)
    (side power σ : ℝ) (powerLow : 2 < power) (powerHigh : power ≤ V.power) (σ0 : 0 < σ)
    (eps cap : Fin m → ℝ) (eps0 : ∀ j, 0 < eps j) (cap0 : ∀ j, 0 < cap j)
    (keptEps : ∀ j ∈ (P.working answer).retainedJoins, eps j ≤ (P.working answer).maximumJoinEpsilon j)
    (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (zero : ∀ t < exponentCoordinates m ν p,
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) t))
    (prepare : ∀ t ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p),
      ∀ ε : ℝ, 0 < ε → P.PreciseLaterAt answer
        (childRequestAt C (P.working answer) p (exponentCoordinates m ν) t 1 one_pos)
        eps (fun j => min (cap j) ε))
    (R₀ : PacketRequest m n k b) :
    let R := P.working answer
    ∃ L θ A c₀ : ℝ, 0 < θ ∧ 0 < c₀ ∧
      ∀ Seed : ControlledHistoryFamily D R₀ → Prop,
        (∀ S : ControlledHistoryFamily D R₀, D.uniform_forward_anchors.certified R₀ S → Seed S →
          ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p (exponentCoordinates m ν)),
            WindowWorkingPrefixWithNumbers V near growth O R clock side power σ eps Q ∧
            CofinalRoomAdvance S Q.source N advance) →
        ∀ S : ControlledHistoryFamily D R₀, D.uniform_forward_anchors.certified R₀ S → Seed S →
          Nonempty (WorkingLabelRead S p (exponentCoordinates m ν) c hp L θ A power c₀) := by
  dsimp only
  let ell := exponentCoordinates m ν
  let R := P.working answer
  have earlier (t : ℝ) (ht : t ∈ earlierChildSet C p ell c) : t ∈ earlierChildSet C p ell (ell p) :=
    ⟨ht.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp ht.2).trans (Set.mem_Iio.mp hc.2))⟩
  obtain ⟨prior, servePrior⟩ :=
    exists_preparedWorkingEarlierAtRate P chooseNext certify regime answer p ell hp c
      O clock clock0 side power σ powerLow powerHigh σ0 eps cap eps0 cap0 keptEps
      (fun t ht => zero t (Set.mem_Iio.mp (earlier t ht).2)) (fun t ht => prepare t (earlier t ht))
  obtain ⟨δ, δ0, gap⟩ := childGapAt (C := C) p ell c
  obtain ⟨numbers, shift, weight, _, serve⟩ := exists_preparedWorkingDonorAtRate P chooseNext certify regime answer p ell c hp O 1 one_pos side eps cap eps0 cap0 keptEps δ δ0 gap
    (zero c (Set.mem_Iio.mp hc.2)) clock clock0 σ0 prior (prepare c hc)
  let L := advance + numbers.clock
  refine ⟨L, numbers.angle / 2, weight + 3, numbers.precision, half_pos numbers.positive_angle,
    numbers.positive_precision, ?_⟩
  intro Seed enter S hS seed
  obtain ⟨head, Q, hQ, reached⟩ := enter S hS seed
  obtain ⟨J, T, U, tail, hT, hU⟩ := servePrior Q hQ
  obtain ⟨strip, box, tracked, contains⟩ := hT.strips
  obtain ⟨N, M, parent, donor, chosen, up, parentTail, donorTail, _, paid, room, read⟩ := serve T
    hT.request hT.exact hT.precision_bound hT.fixed_angles hT.side_bound
    hT.control_clock hT.packet_clock hT.family_clock hT.listed U hU strip box tracked contains hT.marked
    power powerLow powerHigh hT.power_bound
  obtain ⟨parentPath, donorPath⟩ :=
    (reached.on_working_prefix_tail tail).working_parent_and_child room parentTail donorTail
  refine ⟨⟨M + N + (J + head), parent, chosen, up, advance, advance + shift,
    parentPath, donorPath, fun i => (read i).1, fun i => (read i).2.1,
    (by simpa only [L, max_comm, add_comm] using add_le_add_left paid.2.2 advance), div_le_div_of_nonneg_right paid.2.1 (by norm_num),
    fun i => ?_, fun i => (read i).2.2.2, paid.1⟩⟩
  rw [(read i).2.2.1]

set_option maxHeartbeats 6500000 in
/-- Serve the finite prefix leading to a designated negative child. -/
theorem exists_preparedWorkingNegativeAfterPrefix
    (P : PreparedScalarAnswers V.carrier C growth)
    (chooseNext : P.PaysPreciseSuccessors D near) (certify : P.CertifiesTracked D near) (regime : PacketRegimeWitness C)
    (ν : Retest.FlagExponent m) (p : Fin m) (hp : p.val + 1 < m)
    (c : ℝ) (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (O : OrdinaryRoom n b) (R₀ : PacketRequest m n k b)
    (zero : ∀ (j : Fin m) (t : ℝ), t < exponentCoordinates m ν j →
      ZeroSubtree C.tree (PacketLabel.child j (prefixCoefficients (exponentCoordinates m ν) j) t))
    (cap : Fin m → ℝ) (cap0 : ∀ j, 0 < cap j)
    (prepare : ∀ (answer : P.Answer) (j : Fin m), j ≤ p →
      (∀ l ∈ (P.working answer).retainedJoins, l < j) →
      (P.working answer).ordinary.larger ⊆ R₀.ordinary.larger →
      ∀ t, t = exponentCoordinates m ν j ∨
        t ∈ earlierChildSet C j (exponentCoordinates m ν) (exponentCoordinates m ν j) →
      ∀ (eps : Fin m → ℝ), (∀ l, 0 < eps l) →
        (∀ l ∈ (P.working answer).retainedJoins, eps l ≤ (P.working answer).maximumJoinEpsilon l) →
      ∀ ε : ℝ, 0 < ε → P.PreciseLaterAt answer
        (childRequestAt C (P.working answer) j (exponentCoordinates m ν) t 1 one_pos)
        eps (fun l => min (cap l) ε))
    (start : Fin m) (below : start ≤ p) (answer : P.Answer) (advance clock side power σ : ℝ)
    (eps : Fin m → ℝ) (clock0 : 0 ≤ clock) (powerLow : 2 < power)
    (powerHigh : power ≤ V.power) (σ0 : 0 < σ) (eps0 : ∀ j, 0 < eps j)
    (keptEps : ∀ j ∈ (P.working answer).retainedJoins, eps j ≤ (P.working answer).maximumJoinEpsilon j)
    (room : (P.working answer).ordinary.larger ⊆ R₀.ordinary.larger)
    (held : ∀ j ∈ (P.working answer).retainedJoins, j < start) :
    ∃ L θ A c₀ : ℝ, 0 < θ ∧ 0 < c₀ ∧
      ∀ Seed : ControlledHistoryFamily D R₀ → Prop,
        (∀ S : ControlledHistoryFamily D R₀, D.uniform_forward_anchors.certified R₀ S → Seed S →
          ∃ (N : ℕ) (Q : TerminalWorkingPrefix D start (exponentCoordinates m ν)),
            WindowWorkingPrefixWithNumbers V near growth O (P.working answer)
              clock side power σ eps Q ∧ CofinalRoomAdvance S Q.source N advance) →
        ∀ S : ControlledHistoryFamily D R₀, D.uniform_forward_anchors.certified R₀ S → Seed S →
          Nonempty (WorkingLabelRead S p (exponentCoordinates m ν) c hp L θ A power c₀) := by
  let ell := exponentCoordinates m ν
  let Ready (j : Fin m) (a : P.Answer) (advance clock side power σ : ℝ) (eps : Fin m → ℝ)
      (Seed : ControlledHistoryFamily D R₀ → Prop) : Prop :=
    ∀ S : ControlledHistoryFamily D R₀, D.uniform_forward_anchors.certified R₀ S → Seed S →
      ∃ (N : ℕ) (Q : TerminalWorkingPrefix D j ell),
        WindowWorkingPrefixWithNumbers V near growth O (P.working a) clock side power σ eps Q ∧
        CofinalRoomAdvance S Q.source N advance
  have build (d : ℕ) : ∀ (j : Fin m), j ≤ p → p.val - j.val = d →
      ∀ (answer : P.Answer) (advance clock side power σ : ℝ) (eps : Fin m → ℝ),
        0 ≤ clock → 2 < power → power ≤ V.power → 0 < σ → (∀ l, 0 < eps l) →
        (∀ l ∈ (P.working answer).retainedJoins, eps l ≤ (P.working answer).maximumJoinEpsilon l) →
        (P.working answer).ordinary.larger ⊆ R₀.ordinary.larger →
        (∀ l ∈ (P.working answer).retainedJoins, l < j) →
      ∃ L θ A c₀ : ℝ, 0 < θ ∧ 0 < c₀ ∧
        ∀ Seed : ControlledHistoryFamily D R₀ → Prop, Ready j answer advance clock side power σ eps Seed →
          ∀ S : ControlledHistoryFamily D R₀, D.uniform_forward_anchors.certified R₀ S → Seed S →
          Nonempty (WorkingLabelRead S p (exponentCoordinates m ν) c hp L θ A power c₀) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j below remain a advance clock side power σ eps clock0 powerLow powerHigh σ0 eps0 kept room held
      rcases lt_or_eq_of_le below with before | same
      · have nextBelow : j.val + 1 ≤ p.val := Fin.lt_def.mp before
        let j' : Fin m := ⟨j.val + 1, nextBelow.trans_lt p.isLt⟩
        obtain ⟨a', shift, clock', side', σ', eps', _, nextClock0, rate0, eps'0, hnextJoins, smaller, kept', step⟩ :=
          exists_preparedWorkingAdvanceAtRate P chooseNext certify regime
            a j ell j'.isLt O clock clock0 side power σ powerLow powerHigh σ0 eps cap eps0 cap0 kept
            (fun t ht => zero j t (Set.mem_Iio.mp ht.2)) (fun t ht => prepare a j below held room t ht eps eps0 kept)
        have held' (l : Fin m) (h : l ∈ (P.working a').retainedJoins) : l < j' := by
          rw [hnextJoins, Finset.mem_insert] at h
          have step : j < j' := Fin.lt_def.mpr (Nat.lt_succ_self j.val)
          exact h.elim (fun equal => equal.symm ▸ step) (fun old => (held l old).trans step)
        let power' := power
        have depth : p.val - j'.val < d := by
          dsimp [j']
          omega
        obtain ⟨L, θ, A, c₀, θ0, c₀0, readLabel⟩ := ih _ depth j' (Fin.le_def.mpr nextBelow) rfl
          a' (advance + shift) clock' side' power' σ' eps' nextClock0
          powerLow powerHigh rate0 eps'0
          (fun l _ => kept' l) (smaller.trans room) held'
        refine ⟨L, θ, A, c₀, θ0, c₀0, fun Seed enter => readLabel Seed ?_⟩
        intro S hS seed
        obtain ⟨N, Q, hQ, reached⟩ := enter S hS seed
        obtain ⟨M, T, hT, next⟩ := step Q hQ
        exact ⟨M + N, T, hT, reached.trans next⟩
      · subst j
        exact exists_preparedWorkingNegativeAtPrefix P chooseNext certify regime
          a p ν hp c O advance clock clock0 side power σ powerLow powerHigh σ0 eps cap eps0 cap0 kept hc
          (zero p) (fun t ht => prepare a p le_rfl held room t (Or.inr ht) eps eps0 kept) R₀
  exact build _ start below rfl answer advance clock side power σ eps clock0 powerLow powerHigh σ0 eps0 keptEps room held

#print axioms exists_preparedWorkingDonorAtRate
#print axioms exists_preparedWorkingEarlierAtRate
#print axioms exists_preparedWorkingAdvanceAtRate
#print axioms exists_preparedWorkingNegativeAtPrefix
#print axioms exists_preparedWorkingNegativeAfterPrefix

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
