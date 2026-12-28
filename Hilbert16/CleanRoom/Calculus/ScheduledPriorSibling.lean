import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveChildren
import Hilbert16.CleanRoom.Calculus.PositiveFringeCost
import Hilbert16.CleanRoom.Calculus.PositiveInsideGap
import Hilbert16.CleanRoom.Calculus.PositiveNegativeNormal
import Hilbert16.CleanRoom.Calculus.PositiveNegativeWeight
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.ScheduledChildMargin
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedFringe
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedValue
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierChildren
import Hilbert16.CleanRoom.Calculus.ScheduledGapNormalized
import Hilbert16.CleanRoom.Calculus.ScheduledPointCleanup
import Hilbert16.CleanRoom.Calculus.SourcePayments
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.PacketCalculus.Arithmetic
/-! # The smaller siblings at the selected transition

Each smaller exponent has the rate from the induction. The
angular ceiling pays its weight on the entire fringe. A common
threshold serves all splits of all the requested words.
Source: `03-separation.tex:1053–1115`, `04-calculus.tex:407–429,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.Series

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b W ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {O : FlagPacketResponse A seed}
  {d : DeletedChild C} {rate lead : ℝ} {w : List (ComplexDerivativeSlot (n + k))}

theorem DeletedChild.JetAt.normalized (jet : d.JetAt O w rate lead) (pos : 0 < rate)
    (tests : O.family.test = A.test) (small : W.maximumJoinEpsilon d.band ≤ gapAngle C rate d.band) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ i z, z ∈ ((O.family.test i).geometry.room d.sign d.band).fringe →
        ForwardTarget A gate i z → lead ≤ familyLead A i z →
        ‖((O.evaluation i).raw d.sign (PacketLabel.child d.band 0 d.exponent)).jet w z‖ ≤
          Real.exp (-(1 + 1 - d.exponent) *
            (((O.family.test i).geometry.determination d.sign d.band).scale d.band z).re) := by
  obtain ⟨M, far, _, named, decay⟩ := jet
  let L := max 1 M
  have L0 : 0 < L := one_pos.trans_le (le_max_left _ _)
  obtain ⟨H, common, scale⟩ := exists_far_fringe_scale_re_le O.family
  obtain ⟨q, large⟩ := exists_level_scale_ge (m := m) (F := F) (b := b) O.family.bufferBound
    (2 * Real.log L / rate)
  let N := rateGapLevelThreshold m q
  refine ⟨⟨far.comparisons ++ H.comparisons ++ N.comparisons⟩,
    (named.append common).append (rateGapLevelThreshold_commonFar A q), ?_⟩
  intro i z fringe ready past
  let T := O.family.test i
  let j := d.band
  have rh := (O.ready_iff i H z.re).mpr ready.left.right.2.2
  have rn := (O.ready_iff i N z.re).mpr ready.right.2.2
  have bound := scale i d.sign j z fringe (T.cut_le_re_of_mem_room fringe.1) rh
  have v0 : 0 ≤ T.path.joinCost j z.re :=
    div_nonneg (Real.exp_pos _).le (T.geometry.rates_positive d.sign j z.re fringe.1.1).le
  have small' := (T.join_epsilon_guard j).trans small
  have short : 2 * T.geometry.epsilon j ≤ 1 := by linarith [small'.trans (min_le_left _ _)]
  have clock := bound.trans (mul_le_of_le_one_left v0 short)
  have cost := (div_le_iff₀ pos).mp ((large q le_rfl T (O.family.buffer_bound i) d.sign j z fringe.1 rn).trans clock)
  have price := decay i z fringe ready.left.left past
  rw [show (A.test i).path = T.path from congrArg PacketTest.path (congrFun tests i).symm] at price
  refine price.trans ((mul_le_mul_of_nonneg_right (le_max_right 1 M) (Real.exp_pos _).le).trans ?_)
  exact le_normalized_of_decay L0 (packetTestScale_nonneg T d.sign j z fringe.1) bound
    (T.geometry.epsilon_positive j).le v0 (gapAngle_loss d.sign j d.member (T.geometry.epsilon_positive j).le small')
    (by rw [mul_comm rate]; exact cost)

set_option maxHeartbeats 1500000 in
theorem priorSibling (ready : ∃ far, CommonFar A far ∧ ResponseAtTargets O far)
    (words : R.derivatives ⊆ W.derivatives) (pos : 0 < rate)
    (tests : O.family.test = A.test) (small : ∀ j, W.maximumJoinEpsilon j ≤ gapAngle C rate j)
    (jets : ∀ e : DeletedChild C, e.Prior d → ∀ w ∈ R.derivatives, e.JetAt O w rate lead) :
    ∃ (B : ℝ) (H : RateThreshold m), CommonFar A H ∧
      ∀ i z, z ∈ ((O.family.test i).geometry.room d.sign d.band).fringe →
        ForwardTarget A H i z → lead ≤ familyLead A i z →
        ∀ x ∈ C.tree.children d.sign d.band 0, x < d.exponent → ∀ w ∈ R.derivatives,
          ‖transitionChildJet (O.evaluation i) d.transition x w z‖ ≤ childWeightFactor F d.band w x B *
            Real.exp (-1 * (((O.family.test i).geometry.determination d.sign d.band).scale d.band z).re) := by
  classical
  let I := {e : DeletedChild C // e.Prior d} × ↥R.derivatives
  letI : Fintype I := Fintype.ofFinite I
  choose gate common pay using fun t : I =>
    (jets t.1.val t.1.property t.2.val t.2.property).normalized pos tests (small _)
  obtain ⟨G, cg, read⟩ := exists_common_threshold_of_finite A gate common
  obtain ⟨B, N, _, cn, normalize⟩ := normalizedChild_bound O ready (asked := R) (fun _ hw => words hw) one_pos
  refine ⟨B, ⟨G.comparisons ++ N.comparisons⟩, cg.append cn, ?_⟩
  intro i z hit target late x child earlier w hw
  let e : DeletedChild C := ⟨d.sign, d.band, d.next, x, child, earlier.trans d.negative⟩
  have before : e.Prior d := Or.inr ⟨rfl, rfl, earlier⟩
  have price := normalize i d.transition x (1 + 1 - x) w hw z hit target.right (by
    intro u hu
    let t : I := (⟨e, before⟩, ⟨u, R.derivatives_sublist w hw u hu⟩)
    exact pay t i z hit ⟨target.1, target.2.1, read target.left.2.2 t⟩ late)
  rw [show x + (1 + 1 - x) - 1 = 1 by ring] at price
  exact price

#print axioms DeletedChild.JetAt.normalized
#print axioms priorSibling

end Hilbert16.CleanRoom.Route
