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
import Hilbert16.CleanRoom.Calculus.PreparedTerminalChild
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingClock
import Hilbert16.CleanRoom.Calculus.TerminalChildSelected
import Hilbert16.CleanRoom.Calculus.TerminalDonorOnTail
import Hilbert16.CleanRoom.Calculus.TerminalEarlierFold
import Hilbert16.CleanRoom.Calculus.TerminalTrackedEarlier
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.Pending.UniformChildEpsilon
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

set_option maxHeartbeats 6500000 in
/-- The selected answer fixes the clock of the upgraded child before the
parent family and before the angles of its actual later tests. -/
theorem earlier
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
    (offset old earlier : ℝ) (offsetNonneg : 0 ≤ offset) :
    let R := P.request answer
    ∃ Vclock : ℝ, ∀ P₀ : UniformPrefixFamily D p ell, P₀.request = R → P₀.source.Exact →
      (∀ i, (P₀.source.family.test i).workingAnchor ≤ (P₀.source.family.test i).path.anchor + offset) →
      ClockValuesAtMost P₀.coupling.control.far.threshold old →
      ClockValuesAtMost P₀.coupling.coupled.bounds.threshold old →
      ClockValuesAtMost P₀.source.family.threshold 0 →
      ∀ U : UniformEarlierUpgrades P₀ c,
      (∀ t (ht : t ∈ earlierChildSet C p ell c), clockValue (U t ht).far ≤ earlier) →
      (∀ h : P₀.request = P.request answer, P.admits answer (h ▸ P₀.source)) →
      ∀ cap : Fin m → ℝ, (∀ j, 0 < cap j) →
      ∃ (N : ℕ) (Q : UniformPrefixFamily D p ell) (U' : UniformChildUpgrade Q c),
        UniformPrefixTail P₀ Q N ∧ clockValue U'.far ≤ Vclock := by
  dsimp only
  let R := P.request answer
  obtain ⟨answer', shift, shift0, _, _, step⟩ :=
    P.child answer p ell c hp requestAngle requestAnglePos extension fit δ hδ hδtree offset old earlier offsetNonneg
  let W := P.request answer'
  let v := selectedChildClockBound old offset shift W.backstep earlier
  let Vclock := selectedDonorClock old v (offset + shift) W.backstep W.safeIntervalLength
    D.uniform_forward_anchors.rateConstant (p.val + 1)
  have v0 : 0 ≤ v := by
    have bound : 0 ≤ offset + shift + 1 := by linarith
    exact bound.trans (le_max_right _ _)
  refine ⟨Vclock, ?_⟩
  intro P₀ req oldExact anchor parentClock boundsClock familyClock U clocks held cap capPos
  obtain ⟨ε, hε, small⟩ := exists_uniform_child_epsilon U
  classical
  let precision (t : ℝ) := if ht : t ∈ earlierChildSet C p ell c then (5 / 8) * (U t ht).precision else 1
  obtain ⟨κ, hκ, κbelow⟩ := exists_pos_le_on (earlierChildSet_finite C p ell c) precision (by
    intro t ht
    simp only [precision, dite_eq_left ht]
    exact mul_pos (by norm_num) (U t ht).precision_positive)
  have κsmall (t : ℝ) (ht : t ∈ earlierChildSet C p ell c) : κ ≤ (5 / 8) * (U t ht).precision := by
    simpa only [precision, dite_eq_left ht] using κbelow t ht
  obtain ⟨J, S, coupling, window, exact', cert, listedClock, same, offset', proxyClock, packetClock, inner,
    _, _, _, _, held', _⟩ :=
    step P₀ req oldExact anchor parentClock boundsClock familyClock U clocks ε κ hε hκ small κsmall
      held cap capPos
  let donor : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c) :=
    ⟨W, S, coupling, window, listedClock, ⟨offset + shift, offset'⟩, cert⟩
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
  obtain ⟨N, Q, upgrade, tail, bounds, _, _⟩ := earlierUpgrade_of_selected_donor P₀ c hp donor
    (fun i => (same i).1) (fun i => (same i).2.2) oldExact exact' parentCert donorCert D.regime
    freeRules zero zero' v0 offset' parentClock proxyClock packetClock (fun j => (inner j).1)
    (fun j => (inner j).2) he angles hacoef coeff coupling.coupled.sourcePrecision_positive le_rfl le_rfl
  exact ⟨N + J, Q, upgrade, tail, bounds⟩

#print axioms earlier

end Hilbert16.CleanRoom.JointGrowth.PreparedTerminalSuccessors
