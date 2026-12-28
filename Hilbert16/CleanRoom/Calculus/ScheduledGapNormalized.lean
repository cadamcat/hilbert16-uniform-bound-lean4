import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveFringeCost
import Hilbert16.CleanRoom.Calculus.PositiveInsideGap
import Hilbert16.CleanRoom.Calculus.PositiveNegativeNormal
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.ScheduledChildTargets
import Hilbert16.CleanRoom.Calculus.ScheduledPointCleanup
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.SourceRequirements
/-! # The angle of a negative term at the gap budget

A single angle at each band absorbs the shift of every deleted
child at the two zero-prefix transitions of budget one. The
constant of the jet estimate enters only the numerical threshold.
Source: `03-separation.tex:91–147`,
`04-calculus.tex:34–77,407–429,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus
open Hilbert16.CleanRoom.Series

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b W ι}
  {seed : ∀ i, PacketFlagEvaluation K (A.test i)} {O : FlagPacketResponse A seed}
  {rate lead : ℝ}

def gapAngle (K : PacketCore Tag F n b) (rate : ℝ) (j : Fin m) : ℝ :=
  min (1 / 2) (min (deletionCap K (rate / 2) ⟨true, j, 0, 1⟩)
    (deletionCap K (rate / 2) ⟨false, j, 0, 1⟩))

theorem gapAngle_pos (pos : 0 < rate) (j : Fin m) : 0 < gapAngle K rate j :=
  lt_min (by norm_num) (lt_min (deletionCap_pos K (half_pos pos) _) (deletionCap_pos K (half_pos pos) _))

theorem gapAngle_loss (s : Bool) (j : Fin m) {a ε : ℝ} (child : a ∈ K.tree.children s j 0)
    (low : 0 ≤ ε) (small : ε ≤ gapAngle K rate j) :
    max (1 + 1 - a) 0 * (2 * ε) ≤ rate / 2 := by
  let t : TransitionRequest m := ⟨s, j, 0, 1⟩
  have cap : ε ≤ deletionCap K (rate / 2) t := by
    cases s
    · exact small.trans ((min_le_right _ _).trans (min_le_right _ _))
    · exact small.trans ((min_le_right _ _).trans (min_le_left _ _))
  have paid := (le_div_iff₀ (mul_pos two_pos (deletionCost_pos K t))).mp cap
  have loss : max (1 + 1 - a) 0 ≤ deletionCost K t := by
    refine max_le ?_ (deletionCost_pos K t).le
    change 1 + 1 - a ≤ 1 + |(1 : ℝ) + 1| + |childLowerBound K.tree s j 0|
    linarith [childLowerBound_le K.tree s j 0 child, neg_le_abs (childLowerBound K.tree s j 0),
      le_abs_self ((1 : ℝ) + 1)]
  exact (mul_le_mul_of_nonneg_right loss (mul_nonneg two_pos.le low)).trans
    ((show deletionCost K t * (2 * ε) = ε * (2 * deletionCost K t) by ring).trans_le paid)

def TargetChildJetsOn {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (O : FlagPacketResponse A seed)
    (asked : PacketRequest m n k b) (rate : ℝ) (on : ι → ℂ → Prop) : Prop :=
  ∃ (K : ℝ) (far : RateThreshold m), 0 ≤ K ∧ CommonFar A far ∧ ResponseAtTargets O far ∧
    ∀ i sign (j : Fin m) z, j.val + 1 < m → z ∈ ((O.family.test i).geometry.room sign j).fringe →
      ForwardTarget A far i z → on i z →
      ∀ a ∈ C.tree.children sign j 0, a < 0 →
        z ∈ (O.evaluation i).domain sign (PacketLabel.child j 0 a) ∧
        ∀ word ∈ asked.derivatives, ‖((O.evaluation i).raw sign (PacketLabel.child j 0 a)).jet word z‖ ≤
          K * Real.exp (-rate * (A.test i).path.joinCost j z.re)

set_option maxHeartbeats 2400000 in
theorem TargetChildJetsOn.gapNormalized {on : ι → ℂ → Prop}
    (children : TargetChildJetsOn O R rate on) (pos : 0 < rate)
    (tests : O.family.test = A.test) (small : ∀ j, W.maximumJoinEpsilon j ≤ gapAngle K rate j) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ i s (j : Fin m) z, j.val + 1 < m → z ∈ ((O.family.test i).geometry.room s j).fringe →
        ForwardTarget A gate i z → on i z →
        ∀ a ∈ K.tree.children s j 0, a < 0 → ∀ w ∈ R.derivatives,
          ‖((O.evaluation i).raw s (PacketLabel.child j 0 a)).jet w z‖ ≤
            Real.exp (-(1 + 1 - a) * (((O.family.test i).geometry.determination s j).scale j z).re) := by
  obtain ⟨M, far, _, named, _, decay⟩ := children
  let L := max 1 M
  have L0 : 0 < L := one_pos.trans_le (le_max_left _ _)
  obtain ⟨H, common, scale⟩ := exists_far_fringe_scale_re_le O.family
  obtain ⟨q, large⟩ := exists_level_scale_ge (m := m) (F := F) (b := b) O.family.bufferBound
    (2 * Real.log L / rate)
  let N := rateGapLevelThreshold m q
  refine ⟨⟨far.comparisons ++ H.comparisons ++ N.comparisons⟩,
    (named.append common).append (rateGapLevelThreshold_commonFar A q), ?_⟩
  intro i s j z before fringe ready past a ha neg w hw
  have target : ForwardTarget A far i z := ready.left.left
  have rh := (O.ready_iff i H z.re).mpr ready.left.right.2.2
  have rn := (O.ready_iff i N z.re).mpr ready.right.2.2
  let T := O.family.test i
  have bound := scale i s j z fringe (T.cut_le_re_of_mem_room fringe.1) rh
  have v0 : 0 ≤ T.path.joinCost j z.re := by
    unfold FreePath.joinCost FreePath.scale
    exact (div_pos (Real.exp_pos _) (T.geometry.rates_positive s j z.re fringe.1.1)).le
  have small' := (T.join_epsilon_guard j).trans (small j)
  have short : 2 * T.geometry.epsilon j ≤ 1 := by linarith [small'.trans (min_le_left _ _)]
  have clock := bound.trans (mul_le_of_le_one_left v0 short)
  have cost := (div_le_iff₀ pos).mp ((large q le_rfl T (O.family.buffer_bound i) s j z fringe.1 rn).trans clock)
  have price := (decay i s j z before fringe target past a ha neg).2 w hw
  have path : (A.test i).path = T.path := congrArg PacketTest.path (congrFun tests i).symm
  rw [path] at price
  refine price.trans ((mul_le_mul_of_nonneg_right (le_max_right 1 M) (Real.exp_pos _).le).trans ?_)
  exact le_normalized_of_decay L0 (packetTestScale_nonneg T s j z fringe.1) bound
    (T.geometry.epsilon_positive j).le v0 (gapAngle_loss s j ha (T.geometry.epsilon_positive j).le small')
    (by rw [mul_comm rate]; exact cost)

theorem TargetChildJets.gapNormalized (children : TargetChildJets O R rate lead) (pos : 0 < rate)
    (tests : O.family.test = A.test) (small : ∀ j, W.maximumJoinEpsilon j ≤ gapAngle K rate j) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ i s (j : Fin m) z, j.val + 1 < m → z ∈ ((O.family.test i).geometry.room s j).fringe →
        ForwardTarget A gate i z → lead ≤ familyLead A i z →
        ∀ a ∈ K.tree.children s j 0, a < 0 → ∀ w ∈ R.derivatives,
          ‖((O.evaluation i).raw s (PacketLabel.child j 0 a)).jet w z‖ ≤
            Real.exp (-(1 + 1 - a) * (((O.family.test i).geometry.determination s j).scale j z).re) := by
  exact TargetChildJetsOn.gapNormalized (on := fun i z => lead ≤ familyLead A i z) children pos tests small

#print axioms TargetChildJetsOn.gapNormalized
#print axioms gapAngle_pos
#print axioms gapAngle_loss
#print axioms TargetChildJets.gapNormalized

end Hilbert16.CleanRoom
