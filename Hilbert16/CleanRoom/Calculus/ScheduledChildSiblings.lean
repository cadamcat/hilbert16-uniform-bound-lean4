import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveChildren
import Hilbert16.CleanRoom.Calculus.PositiveCleanedCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildMargin
import Hilbert16.CleanRoom.Calculus.ScheduledChildWindowBounds
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedValue
import Hilbert16.CleanRoom.Calculus.ScheduledGapDomains
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.ScheduledPriorSibling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.PacketCalculus.Arithmetic
/-! # The sum over siblings at a negative exponent

Smaller exponents use their marked estimates. Every larger
exponent has a fixed gap to the selected child, and the side
weight absorbs its growth in the next band.
Source: `03-separation.tex:1053–1115`, `04-calculus.tex:291–313,494–537`. -/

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

set_option maxHeartbeats 2600000 in
theorem siblings (h : ChildWindowBounds V d R P O rate lead price η ε)
    (ht : d.transition ∈ P.working.transitions) :
    ∃ (B : ℝ) (H : RateThreshold m), 0 ≤ B ∧ CommonFar A H ∧
      ∀ i z, z ∈ ((O.family.test i).geometry.room d.sign d.band).fringe →
        ForwardTarget A H i z → lead ≤ familyLead A i z →
        let x := (((O.family.test i).geometry.determination d.sign d.band).scale d.band z).re
        ∀ w ∈ R.derivatives,
          ∑ c ∈ (O.bounds.transition d.transition ht).truncation.terms.erase d.exponent,
            ‖transitionChildJet (O.evaluation i) d.transition c w z‖ ≤
              B * Real.exp (-(d.exponent + 2 * η) * x) := by
  classical
  obtain ⟨B, G, cg, earlier⟩ := priorSibling h.ready h.pay.2.2.1 h.rate0 h.tests h.angles h.jets
  obtain ⟨H, named, growth⟩ := h.growth
  have common : CommonFar A H := by
    intro e he
    obtain ⟨v, hv, eq⟩ := named e he
    obtain ⟨u, hu, eq'⟩ := O.family_threshold_expressions v hv
    rw [eq, eq']
    exact h.rates u hu
  obtain ⟨D, L, _, cl, later⟩ := weightedChild_bound O h.ready growth
    ⟨H, common, fun _ _ target => target.2.2⟩ (asked := R) h.pay.2.2.1 (fun _ hw => hw) h.distance.1 h.side
  let I := (O.bounds.transition d.transition ht).truncation.terms.erase d.exponent
  let cost (w : List (ComplexDerivativeSlot (n + k))) (c : ℝ) :=
    childWeightFactor F d.band w c B + childWeightFactor F d.band w c D * Real.exp (max price 0)
  have nonneg (w c) : 0 ≤ cost w c := add_nonneg (childWeightFactor_nonneg ..)
    (mul_nonneg (childWeightFactor_nonneg ..) (Real.exp_pos _).le)
  refine ⟨∑ w ∈ R.derivatives, ∑ c ∈ I, cost w c, ⟨G.comparisons ++ L.comparisons⟩,
    Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun c _ => nonneg w c, cg.append cl, ?_⟩
  intro i z hit target late x w hw
  have x0 : 0 ≤ x := packetTestScale_nonneg _ _ _ _ hit.1
  have each (c) (hc : c ∈ I) : ‖transitionChildJet (O.evaluation i) d.transition c w z‖ ≤
      cost w c * Real.exp (-(d.exponent + 2 * η) * x) := by
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hc
    rw [h.cuts.1] at mem
    have child := (((P.truncation d.transition ht).exact_terms c).mp mem).1
    rcases lt_or_gt_of_ne ne with before|after
    · have low : -1 ≤ -(d.exponent + 2 * η) := by linarith [h.distance.1, h.distance.2.1]
      refine (earlier i z hit target.left late c child before w hw).trans
        (mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right low x0))
          (Real.exp_pos _).le (nonneg w c))
      exact le_add_of_nonneg_right (mul_nonneg (childWeightFactor_nonneg ..) (Real.exp_pos _).le)
    have use := gapInventory_child d.transition (d.asked h.budget h.gaps) rfl c
      (planned_terms_subset d.transition ht le_rfl mem)
    have low : -(c - 2 * η) ≤ -(d.exponent + 2 * η) := by linarith [h.distance.2.2 c child after]
    exact (later i d.transition c d.next use w hw z hit target.right).trans
      (mul_le_mul (le_add_of_nonneg_left (childWeightFactor_nonneg ..))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right low x0)) (Real.exp_pos _).le (nonneg w c))
  refine (Finset.sum_le_sum each).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun u => ∑ c ∈ I, cost u c)
    (fun u _ => Finset.sum_nonneg fun c _ => nonneg u c) hw) (Real.exp_pos _).le

#print axioms siblings

end Hilbert16.CleanRoom.Route.ChildWindowBounds
