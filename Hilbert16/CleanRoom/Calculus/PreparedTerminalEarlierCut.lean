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
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PreparedTerminalChildCut
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalOuterShapeClock
import Hilbert16.CleanRoom.Calculus.TerminalTrackedEarlier
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeOnTail
import Hilbert16.CleanRoom.Calculus.TerminalWorkingDonor
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.SubtreePrelim
/-! # Earlier-child estimates on prepared successors

Source: `03-separation.tex:91–112,142–172,1065–1116,1211–1287,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.PreparedTerminalSuccessors

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} (P : PreparedTerminalSuccessors D)

private theorem certifiedTail_cast {R R' : PacketRequest m n k b} (same : R = R')
    (S : ControlledHistoryFamily D R) (n : ℕ)
    (certified : D.uniform_forward_anchors.certified R'
      ((same ▸ S : ControlledHistoryFamily D R').reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n))) :
    D.uniform_forward_anchors.certified R (S.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)) := by
  subst R'
  exact certified

theorem exists_working_child_epsilon {D : PacketData C} {p : Fin m} {ell : Space m}
    {P : TerminalWorkingPrefix D p ell} {a : ℝ} (U : WorkingEarlierUpgrades P a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c (hc : c ∈ earlierChildSet C p ell a),
      2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision := by
  classical
  have hS : (earlierChildSet C p ell a).Finite := earlierChildSet_finite C p ell a
  -- The ceiling imposed by one earlier child.
  let cap : ℝ → ℝ := fun c =>
    if hc : c ∈ earlierChildSet C p ell a then
      min ((U c hc).epsilon / 2) ((U c hc).precision / (4 * (a - c)))
    else 1
  have hcapeq : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      cap c = min ((U c hc).epsilon / 2) ((U c hc).precision / (4 * (a - c))) := by
    intro c hc
    simp [cap, dite_eq_left hc]
  have hcappos : ∀ c (hc : c ∈ earlierChildSet C p ell a), 0 < cap c := by
    intro c hc
    have hlt : c < a := hc.2
    have h1 : 0 < (U c hc).epsilon := (U c hc).epsilon_positive
    have h2 : 0 < (U c hc).precision := (U c hc).precision_positive
    have h4 : (0 : ℝ) < 4 * (a - c) := mul_pos (by norm_num) (sub_pos.mpr hlt)
    rw [hcapeq c hc]
    exact lt_min (div_pos h1 (by norm_num)) (div_pos h2 h4)
  -- Take the minimum of one and all the finitely many child ceilings.
  let caps : Finset ℝ := insert (1 : ℝ) (hS.toFinset.image cap)
  have hcapsne : caps.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨caps.min' hcapsne, ?_, ?_⟩
  · rcases Finset.mem_insert.mp (caps.min'_mem hcapsne) with h1 | himg
    · rw [h1]
      norm_num
    · obtain ⟨c, hcF, hcEq⟩ := Finset.mem_image.mp himg
      rw [← hcEq]
      exact hcappos c (hS.mem_toFinset.mp hcF)
  · intro c hc
    have hle : caps.min' hcapsne ≤ cap c :=
      caps.min'_le (cap c) (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨c, hS.mem_toFinset.mpr hc, rfl⟩))
    have hlt : c < a := hc.2
    have hleft : cap c ≤ (U c hc).epsilon / 2 := by
      rw [hcapeq c hc]
      exact min_le_left _ _
    have hright : cap c ≤ (U c hc).precision / (4 * (a - c)) := by
      rw [hcapeq c hc]
      exact min_le_right _ _
    constructor
    · have hkey : 2 * cap c ≤ (U c hc).epsilon := by
        have h := (le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).mp hleft
        rw [mul_comm (cap c) 2] at h
        exact h
      have hmono : 2 * caps.min' hcapsne ≤ 2 * cap c := by linarith
      exact hmono.trans hkey
    · have h4 : (0 : ℝ) < 4 * (a - c) := mul_pos (by norm_num) (sub_pos.mpr hlt)
      have hkey : 4 * (a - c) * cap c ≤ (U c hc).precision := by
        have h := (le_div_iff₀ h4).mp hright
        rw [mul_comm (cap c) (4 * (a - c))] at h
        exact h
      have hmono : 4 * (a - c) * caps.min' hcapsne ≤ 4 * (a - c) * cap c :=
        mul_le_mul_of_nonneg_left hle h4.le
      exact hmono.trans hkey

set_option maxHeartbeats 6500000 in
/-- The selected answer fixes the clock of the upgraded child before the
parent family and before the angles of its actual later tests. -/
theorem earlierAtWorkingCut
    (answer : P.Answer) (p : Fin m) (ell : Space m) (c : ℝ) (hp : p.val + 1 < m)
    (requestAngle : ℝ) (requestAnglePos : 0 < requestAngle)
    (extension : let R := P.request answer
      LaterRequestExtension R (childRequestAt C R p ell c requestAngle requestAnglePos))
    (fit : let R := P.request answer
      OrdinaryRoomFits C R (childRequestAt C R p ell c requestAngle requestAnglePos))
    (δ : ℝ) (hδ : 0 < δ)
    (hδtree : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → c < t →
      t < max 0 (childBudget c) + 1 → c + δ ≤ t)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (old earlier : ℝ) (earlier0 : 0 ≤ earlier) :
    let R := P.request answer
    ∃ Vclock : ℝ, ∀ P₀ : TerminalWorkingPrefix D p ell, P₀.request = R → P₀.source.Exact →
      (∃ t ∈ P₀.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) →
      ClockValuesAtMost P₀.coupling.control.far.threshold old →
      ClockValuesAtMost P₀.coupling.coupled.bounds.threshold old →
      ClockValuesAtMost P₀.source.family.threshold 0 →
      ∀ U : WorkingEarlierUpgrades P₀ c,
      (∀ t (ht : t ∈ earlierChildSet C p ell c), max (clockValue (U t ht).far) (U t ht).lead ≤ earlier) →
      (∀ h : P₀.request = P.request answer, P.admits answer (h ▸ P₀.source)) →
      ∀ cap : Fin m → ℝ, (∀ j, 0 < cap j) →
      ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (U' : WorkingChildUpgrade Q c),
        WorkingPrefixTail P₀ Q N ∧ max (clockValue U'.far) U'.lead ≤ Vclock := by
  dsimp only
  let R := P.request answer
  obtain ⟨answer', shift, shift0, _, _, step⟩ :=
    P.childAtWorkingCut answer p ell c hp requestAngle requestAnglePos extension fit δ hδ hδtree old earlier earlier earlier0
  let W := P.request answer'
  let v := workingChildClockBound old 0 0 earlier
  let rate := D.uniform_forward_anchors.rateConstant
  let clock := max 0 (max old (selectedUpgradeClock v W.safeIntervalLength rate (p.val + 1) + 4))
  let lead := shift + selectedUpgradeMargin v W.backstep W.safeIntervalLength rate (p.val + 1) + 4
  have v0 : 0 ≤ v := (le_max_right old 0).trans (le_max_left _ _)
  refine ⟨max clock lead, ?_⟩
  intro P₀ req oldExact listedParent parentClock boundsClock familyClock U earlierBounds held cap capPos
  obtain ⟨ε, hε, small⟩ := exists_working_child_epsilon U
  classical
  let precision (t : ℝ) := if ht : t ∈ earlierChildSet C p ell c then (5 / 8) * (U t ht).precision else 1
  obtain ⟨κ, hκ, κbelow⟩ := exists_pos_le_on (earlierChildSet_finite C p ell c) precision (by
    intro t ht
    simp only [precision, dite_eq_left ht]
    exact mul_pos (by norm_num) (U t ht).precision_positive)
  have κsmall (t : ℝ) (ht : t ∈ earlierChildSet C p ell c) : κ ≤ (5 / 8) * (U t ht).precision := by
    simpa only [precision, dite_eq_left ht] using κbelow t ht
  obtain ⟨J, S, coupling, window, exact', cert, listedClock, same, proxyClock, packetClock, inner,
    _, _, _, _, held', _⟩ :=
    step P₀ req oldExact parentClock boundsClock familyClock U
      (fun child hc e he tuning => (le_clockValue he tuning).trans ((le_max_left _ _).trans (earlierBounds child hc)))
      (fun child hc => (le_max_right _ _).trans (earlierBounds child hc)) ε κ hε hκ small κsmall
      held cap capPos
  let donor : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c) :=
    ⟨W, S, coupling, window, cert⟩
  have parentCert (n : ℕ) : D.uniform_forward_anchors.certified P₀.request
      (P₀.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)) :=
    certifiedTail_cast req P₀.source n (P.certified answer _ (P.tail answer (req ▸ P₀.source) (held req) n))
  have donorCert (n : ℕ) : D.uniform_forward_anchors.certified donor.request
      (donor.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)) :=
    P.certified answer' _ (P.tail answer' _ held' n)
  have freeRules i : FollowsFreeRules (S.family.test i).path := S.family.free_rules i
  obtain ⟨e, he, eLow⟩ := exists_pos_le_on (Set.finite_univ (α := Fin m)) S.controls.epsilon
    (fun j _ => S.controls.epsilon_positive j)
  have angles i j : e ≤ (S.family.test i).geometry.epsilon j := by
    rw [S.controls.epsilon_fixed i j]
    exact eLow j (Set.mem_univ _)
  obtain ⟨acoef, hacoef, coeff⟩ := exists_positive_coefficient_lower F.coefficient
  have zero' : CoupledSubtreeZero C ⟨p.val + 1, hp⟩ (Function.update ell p c) :=
    ZeroTargets.coupledSubtreeZero_of_child_zero zero
  obtain ⟨N, Q, upgrade, tail, bounds, leadBound, _, _⟩ := earlierUpgrade_on_workingCut P₀ c hp donor
    (fun i => (same i).1) (fun i => (same i).2.2) oldExact exact' parentCert donorCert D.regime
    freeRules zero zero' v0 shift0 (fun i => (same i).2.1) listedParent parentClock proxyClock packetClock (fun j => (inner j).1)
    (fun j => (inner j).2) he (fun i j _ => angles i j) hacoef coeff coupling.coupled.sourcePrecision_positive le_rfl le_rfl
  exact ⟨N + J, Q, upgrade, tail, max_le_max bounds leadBound⟩

#print axioms earlierAtWorkingCut

end Hilbert16.CleanRoom.JointGrowth.PreparedTerminalSuccessors
