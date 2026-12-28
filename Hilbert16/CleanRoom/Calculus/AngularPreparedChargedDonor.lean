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
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularCriticalPieceFloors
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedRatios
import Hilbert16.CleanRoom.Calculus.AngularMeasuredDonorUpgrade
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargedChild
import Hilbert16.CleanRoom.Calculus.AngularPreparedNumericCharges
import Hilbert16.CleanRoom.Calculus.AngularPreparedNumericChild
import Hilbert16.CleanRoom.Calculus.AngularRectangleMeasuredCosts
import Hilbert16.CleanRoom.Calculus.AngularRetainedPieceSources
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixCharges
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.NumberEarlierUpgrades
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.PositiveGaps
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalTrackedAdvance
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeOnTail
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.SubtreePrelim
/-! # The prepared zero child's fixed charge and reading angle

The physical floor comes from the original prefix labels and the
inherited seam, and is fixed before the marked family.
Source: 03-separation.tex:959–1115,1236–1287,1335–1427;
04-calculus.tex:40–77,504–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}

set_option maxHeartbeats 6500000 in
/-- The selected donor pays both the earlier child's estimate and the
room comparison needed to read the child at cofinal input points. -/
theorem exists_preparedWorkingDonorAtCharges
    (P : PreparedScalarAnswers V.carrier C growth)
    (chooseNext : P.PaysPreciseSuccessorsWithCharges D near) (certify : P.CertifiesTracked D near) (regime : PacketRegimeWitness C)
    (answer : P.Answer) (p : Fin m) (ell : Space m) (c : ℝ) (hp : p.val + 1 < m)
    (O₁ : OrdinaryRoom n b) (requestAngle : ℝ) (requestAnglePos : 0 < requestAngle)
    (side : ℝ) (eps cap : Fin m → ℝ)
    (eps0 : ∀ j, 0 < eps j) (cap0 : ∀ j, 0 < cap j)
    (keptEps : ∀ j ∈ (P.working answer).retainedJoins, eps j ≤ (P.working answer).maximumJoinEpsilon j)
    (δ : ℝ) (δ0 : 0 < δ)
    (gap : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → c < t →
      t < max 0 (childBudget c) + 1 → c + δ ≤ t)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (old : ℝ) (old0 : 0 ≤ old) {parentJoin r : ℝ} (parentJoin0 : 0 < parentJoin) (r0 : 0 < r)
    (prior : ∀ t ∈ earlierChildSet C p ell c, EarlierUpgradeNumbers)
    (prepare : ∀ ε : ℝ, 0 < ε → P.PreciseLaterAtWithCharges answer
      (childRequestAt C (P.working answer) p ell c requestAngle requestAnglePos) eps
        (fun j => min (cap j) ε)
        (prefixPieceCharge C (criticalPieceLabels ⟨p.val + 1, hp⟩ (Function.update ell p c)) r)) :
    let R := P.working answer
    ∃ (numbers : EarlierUpgradeNumbers) (shift weight : ℝ), 0 ≤ shift ∧
      ∀ P₀ : TerminalWorkingPrefix D p ell, P₀.request = R → P₀.source.Exact →
        (∀ i sign, parentJoin ≤ (P₀.coupling.coupled.packet i sign).joinPrecision) → (∀ i j, (P₀.source.family.test i).geometry.epsilon j = eps j) →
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
          (∀ i sign, (Q.coupling.coupled.packet i sign).joinPrecision =
            (P₀.coupling.coupled.packet (i + (M + N)) sign).joinPrecision) ∧ numbers.PaysWorking U' ∧
          CofinalRoomAdvance P₀.source donor.source N shift ∧
          ∀ i, (U'.upgrade i).contourHistory = T.source.history i ∧ p < (U'.upgrade i).contourLevel ∧
            (U'.upgrade i).selected.geometry.sideWeight = weight ∧
            power ≤ (U'.upgrade i).selected.geometry.sidePower := by
  dsimp only
  let R := P.working answer
  obtain ⟨ε, κ, earlier, ε0, κ0, earlier0, pays⟩ :=
    exists_working_child_controls_before (D := D) c prior
  obtain ⟨answer', shift, weight, seam, shift0, _, _, seam0, _, step⟩ :=
    exists_preparedWorkingChildWithCharges P chooseNext certify
      answer p ell c hp O₁ requestAngle requestAnglePos side eps cap eps0 cap0 keptEps
      ε κ ε0 κ0 δ δ0 gap old earlier earlier earlier0 parentJoin0 (prepare ε ε0)
  let σChild := min (r / 2) ((min (seam / 2) 1) ^ 2)
  have halfSeam0 : 0 < min (seam / 2) 1 := lt_min (half_pos seam0) one_pos
  have σChild0 : 0 < σChild := lt_min (half_pos r0) (pow_pos halfSeam0 2)
  have σChild1 : σChild ≤ 1 := by
    refine (min_le_right _ _).trans ?_
    simpa only [one_pow] using pow_le_pow_left₀ halfSeam0.le (min_le_right (seam / 2) 1) 2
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
  obtain ⟨e, he, eLow⟩ := exists_pos_le_of_finite
    (fun j : (Finset.Iic p) => angles' j.val) (fun j => positiveAngle j.val)
  obtain ⟨acoef, hacoef, coeff⟩ := exists_positive_coefficient_lower F.coefficient
  let sumAngles := ∑ j, angles' j
  let sumCoefficients := ∑ r, ∑ l, |F.coefficient r l|
  let precision := weightedUpgradeRate m σChild e (3 * (Real.exp 1 + 1)) 6 acoef sumCoefficients sumAngles
  have precision0 : 0 < precision :=
    weightedUpgradeRate_pos m σChild0 he (by positivity) hacoef
      (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.sum_nonneg fun j _ => (positiveAngle j).le)
  have v0 : 0 ≤ v := le_trans (le_max_right old 0) (le_max_left _ _)
  let numbers : EarlierUpgradeNumbers := ⟨precision, e, clock, precision0, he⟩
  refine ⟨numbers, shift, weight, shift0, ?_⟩
  intro P₀ req oldExact parentJoined angles sideBound parentClock boundsClock familyClock listed U receipts strip box
    tracked boxFit held power powerLow powerHigh powers
  obtain ⟨small, smallκ, clocks⟩ := pays U receipts
  have oldClocks t ht : ClockValuesAtMost (U t ht).far earlier :=
    fun e member clock => (le_clockValue member clock).trans ((le_max_left _ _).trans (clocks t ht))
  have leads t ht : (U t ht).lead ≤ earlier := (le_max_right _ _).trans (clocks t ht)
  obtain ⟨N, S, coupling, window, exact', cert, _, same, proxyClock, packetClock, inner,
    actualAngles, actualWeight, _, _, origins, actualPower, _, _, tracked', held', rooms, charges⟩ :=
    step P₀ req oldExact parentJoined angles sideBound parentClock boundsClock familyClock U oldClocks leads small smallκ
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
  have donorAngles i j (hj : j ≤ p) : e ≤ (S.family.test i).geometry.epsilon j :=
    (eLow ⟨j, Finset.mem_Iic.mpr hj⟩).trans_eq (actualAngles i j).symm
  have original : OriginalCriticalPieceFloor S.bounds ⟨p.val + 1, hp⟩ (Function.update ell p c) (2 * σChild) := by
    have on := OriginalCriticalPieceFloor.of_atomCharges S.bounds Subset.rfl charges
    intro q band atom word dir mechanism active
    refine le_trans ?_ (on q band atom word dir mechanism active)
    dsimp only [σChild]
    linarith only [min_le_left (r / 2) ((min (seam / 2) 1) ^ 2)]
  have measured := critical_coupled_floors_of_original S.bounds
    (fun i sign q => (origins i sign q).imp id ((min_le_right _ _).trans ·)) original
  have capSum : ∑ j, coupling.control.epsilon j ≤ sumAngles := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← coupling.control.epsilon_fixed 0 j]
    exact (actualAngles 0 j).le
  have zero' : CoupledSubtreeZero C ⟨p.val + 1, hp⟩ (Function.update ell p c) :=
    ZeroTargets.coupledSubtreeZero_of_child_zero zero
  obtain ⟨M, Q, upgrade, T, tail, _, joinKept, bounds, lead, angle, rate, donorTail, control⟩ :=
    earlierUpgrade_on_workingCut_withMeasuredRates P₀ c hp donor
      (fun i => (same i).1) (fun i => (same i).2.2) oldExact exact' parentCert donorCert regime
      freeRules zero zero' v0 shift0 (fun i => (same i).2.1) listed
      parentClock proxyClock packetClock (fun j => (inner j).1)
      (fun j => (inner j).2) he donorAngles hacoef coeff σChild0 σChild1 measured.1 measured.2 capSum
  have fixedPrecision : precision ≤ upgrade.precision := by
    simpa only [precision, sumCoefficients] using rate
  have advance : CofinalRoomAdvance P₀.source donor.source N shift :=
    ⟨fun i => (same i).1, fun i => (same i).2.2, fun i => (same i).2.1, rooms⟩
  refine ⟨N, M, Q, donor, T, upgrade, tail, donorTail, joinKept, ⟨fixedPrecision, angle, max_le (bounds.trans (le_max_left _ _)) (lead.trans (le_max_right _ _))⟩, advance, fun i => ?_⟩
  obtain ⟨history, level, weightRead, powerRead⟩ := control i
  refine ⟨history, by rw [level]; exact Nat.lt_succ_self p.val, weightRead.trans (actualWeight (i + M)), ?_⟩
  rw [powerRead, actualPower]

#print axioms exists_preparedWorkingDonorAtCharges

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
