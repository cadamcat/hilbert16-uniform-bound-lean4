import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChildIsolation.FiniteBudget
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveChildren
import Hilbert16.CleanRoom.Calculus.ScheduledChildBalance
import Hilbert16.CleanRoom.Calculus.ScheduledChildMargin
import Hilbert16.CleanRoom.Calculus.ScheduledChildSiblings
import Hilbert16.CleanRoom.Calculus.ScheduledChildUnshiftBound
import Hilbert16.CleanRoom.Calculus.ScheduledChildWindowBounds
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedValue
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeLimit
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.PacketCalculus.Arithmetic
/-! # Isolating a negative child on the selected collar

The original exponent gap controls all the requested independent
jets after removing the weight. The order affects the common
constant and numerical threshold, while the decay rate uses only
the original margin and the lower bound on the angle.
Source: `03-separation.tex:1053–1115,1335–1374`,
`04-calculus.tex:291–313,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route.ChildWindowBounds

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open JointGrowth JointGrowth.ReserveDraft.PreparedListAnswerData Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {R Q : PacketRequest m n k b}
  {ι : Type} {P : PlannedPacketRequest C Q} {A : ControlledPacketTests F b P.working ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {O : FlagPacketResponse A seed}
  {d : DeletedChild C} {rate lead price η ε : ℝ}

set_option maxHeartbeats 1650000 in
theorem weighted (h : ChildWindowBounds V d R P O rate lead price η ε) :
    ∃ (B : ℝ) (H : RateThreshold m), 0 ≤ B ∧ CommonFar A H ∧
      ∀ i z, z ∈ ((O.family.test i).geometry.room d.sign d.band).collar →
        ForwardTarget A H i z → lead + wedgeDelay m ≤ familyLead A i z →
        let x := (((O.family.test i).geometry.determination d.sign d.band).scale d.band z).re
        ∀ w ∈ R.derivatives,
          ‖transitionChildJet (O.evaluation i) d.transition d.exponent w z‖ ≤
            B * Real.exp (-(d.exponent + 2 * η) * x) := by
  obtain ⟨B, G, b0, cg, pay⟩ := h.parent
  obtain ⟨D, L, d0, cl, sum⟩ := h.siblings h.listed
  obtain ⟨N, cn, on⟩ := h.ready
  have pos := O.bounds.constant_positive
  refine ⟨B + O.bounds.constant + D, ⟨G.comparisons ++ L.comparisons ++ N.comparisons⟩,
    by positivity, (cg.append cl).append cn, ?_⟩
  intro i z hit target late x w hw
  have fringe := Hilbert16.ChildIsolation.BandRoom.collar_subset_fringe _ hit
  have charge := sum i z fringe target.left.right
    ((le_add_of_nonneg_right (wedgeDelay_nonneg m)).trans late) w hw
  have base := pay i z hit target.left.left late w hw
  have balance := childBalance O d.transition h.listed _ (h.term h.listed) w (h.pay.2.2.1 hw) i
    (z := z) ⟨fringe, (O.family.test i).cut_le_re_of_mem_room hit.1, (on i z target.right).2⟩
  have x0 : 0 ≤ x := packetTestScale_nonneg _ _ _ _ hit.1
  have low : -d.transition.budget ≤ -(d.exponent + 2 * η) := by
    change -(1 : ℝ) ≤ _
    linarith [h.distance.1, h.distance.2.1]
  rw [add_mul, add_mul]
  exact balance.trans (add_le_add (add_le_add base (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right low x0)) pos.le)) charge)

set_option maxHeartbeats 1650000 in
theorem isolate (h : ChildWindowBounds V d R P O rate lead price η ε)
    (w) (hw : w ∈ R.derivatives) :
    ∃ (B : ℝ) (H : RateThreshold m), 0 ≤ B ∧ CommonFar A H ∧
      ∀ i z, z ∈ ((O.family.test i).geometry.room d.sign d.band).collar →
        ForwardTarget A H i z → lead + wedgeDelay m ≤ familyLead A i z →
        ‖((O.evaluation i).raw d.sign (PacketLabel.child d.band 0 d.exponent)).jet w z‖ ≤
          B * Real.exp (-(η * collarFraction ε) * (O.family.test i).path.joinCost d.band z.re) := by
  obtain ⟨B, G, b0, cg, paid⟩ := h.weighted
  obtain ⟨D, L, _, cl, remove⟩ := unshiftBound (Q := R) O h.ready h.pay.2.2.1 h.distance.1
  obtain ⟨N, cn, lower⟩ := collarLower O.family h.angle
  let factor := childWeightFactor F d.band w (-d.exponent) D
  have nonneg : 0 ≤ factor := childWeightFactor_nonneg ..
  refine ⟨factor * B, ⟨G.comparisons ++ L.comparisons ++ N.comparisons⟩,
    mul_nonneg nonneg b0, (cg.append cl).append cn, ?_⟩
  intro i z hit target late
  have fringe := Hilbert16.ChildIsolation.BandRoom.collar_subset_fringe _ hit
  have first := remove i d.transition d.exponent B b0 w hw z fringe target.left.right
    (paid i z hit target.left.left late)
  have size := lower i d.sign z hit ((O.ready_iff i _ _).mpr target.right.2.2)
  rw [mul_assoc, neg_mul, mul_assoc]
  refine first.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) b0) nonneg)
  rw [neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left size h.distance.1.le)

#print axioms weighted
#print axioms isolate

end Hilbert16.CleanRoom.Route.ChildWindowBounds
