import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveGapTransfer
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledJetEstimates
import Hilbert16.CleanRoom.Calculus.ScheduledJetGap
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.CleanRoom.Calculus.ScheduledSlabInput
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeGlue
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeSeams
import Hilbert16.CleanRoom.Calculus.SourcePayments
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
/-! # The common defect estimate on all coupled bands of one jet

Sum the constants of the pure pieces and absorb the fixed power
of the cutoff in the adjacent gap. The resulting bound is integrable
on the common horizontal strip and uniform in its left cut.
Source: `03-separation.tex:270–294,337–411,435–481`,
`04-calculus.tex:34–77,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.Series
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {O : FlagPacketResponse A seed} {p : Fin m}
  {w : List (ComplexDerivativeSlot (n + k))} {lead : ℝ}

namespace JetWeight

variable (W : JetWeight F p)

set_option maxHeartbeats 1300000 in
theorem piecePrices (O : FlagPacketResponse A seed) (rates : CommonFar A A.threshold)
    (hw : w ∈ R.derivatives) (labels : ∀ s (j : Fin m), (s, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ R.labels)
    (coeff : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain) :
    ∃ (H : RateThreshold m) (K : ℝ), CommonFar A H ∧ 0 ≤ K ∧
      ∀ i s j, j ≤ p → ∀ z ∈ ((O.family.test i).geometry.room s j).belowSide,
        H.Ready (A.test i).path z.re →
        ContDiffAt ℝ 1 (W.error (O.evaluation i) s j w) z ∧
        ‖pathDefect (W.error (O.evaluation i) s j w) z‖ ≤ K * Real.exp (-z.re) := by
  classical
  let I := Bool × {j : Fin m // j ≤ p}
  choose gate _ cost bound using fun a : I =>
    W.bandEstimates O rates a.2.property hw (labels a.1 a.2.val) coeff
  obtain ⟨G, named, ready⟩ := exists_common_threshold_of_finite A gate (fun a => (bound a).common)
  obtain ⟨L, cl, time⟩ := bandClockThreshold O.family 0
  let K := ∑ a : I, cost a
  refine ⟨⟨G.comparisons ++ L.comparisons⟩, K, named.append cl,
    Finset.sum_nonneg fun a _ => (bound a).nonnegative, ?_⟩
  intro i s j hj z hit r
  let a : I := (s, ⟨j, hj⟩)
  obtain ⟨rg, rl⟩ := (RateThreshold.ready_append G L).mp r
  have clock := time i z.re ((O.family.test i).geometry.commonStart_lt_of_mem_room hit.1)
    ((O.ready_iff i _ _).mpr rl)
  have pay : cost a ≤ K := Finset.single_le_sum (f := cost) (fun x _ => (bound x).nonnegative)
    (Finset.mem_univ _)
  exact ⟨(bound a).smooth i z hit (ready rg a), clock.decay hit.1 (norm_nonneg _)
    (((bound a).defect i z hit (ready rg a)).trans pay)⟩

set_option maxHeartbeats 2200000 in
theorem coupledDefect (rates : CommonFar A A.threshold) (angular : O.family.InAngularRooms)
    (hw : w ∈ Q.derivatives) (words : Q.derivatives ⊆ R.derivatives) (empty : [] ∈ R.derivatives)
    (labels : ∀ s (j : Fin m), (s, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ R.labels)
    (coeff : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (gaps : JetGapsBelow O w lead p.val) :
    ∃ (N : RateThreshold m) (σ : ∀ i, StateSeams (O.family.test i) N p) (H : RateThreshold m) (K : ℝ),
      CommonFar A H ∧ 0 ≤ K ∧
      ∀ i s z, z ∈ coupledDomain (O.family.test i).geometry s p →
        H.Ready (A.test i).path z.re → lead ≤ familyLead A i z →
        let f := (σ i).glue s (fun j => W.error (O.evaluation i) s j w)
        ContDiffAt ℝ 1 f z ∧ ‖pathDefect f z‖ ≤ K * Real.exp (-z.re) := by
  obtain ⟨N, D, σ, _, cn, cutoff⟩ := wedgeSeams O rates angular empty p
  obtain ⟨H, K, ch, nonneg, pure⟩ := W.piecePrices O rates (words hw) labels coeff
  obtain ⟨G, cg, jump⟩ := W.weightedGapBelow (D + 1) (Nat.le_succ _) gaps rates one_pos
  obtain ⟨L, cl, time⟩ := bandClockThreshold O.family 0
  refine ⟨N, σ, ⟨N.comparisons ++ H.comparisons ++ G.comparisons ++ L.comparisons⟩, 2 * K + 2,
    ((cn.append ch).append cg).append cl, by positivity, ?_⟩
  intro i s z inside ready late
  obtain ⟨r, rl⟩ := (RateThreshold.ready_append _ L).mp ready
  obtain ⟨r, rg⟩ := (RateThreshold.ready_append _ G).mp r
  obtain ⟨rn, rh⟩ := (RateThreshold.ready_append N H).mp r
  let T := O.family.test i
  have clock := time i z.re (T.geometry.commonStart_lt_of_mem_coupledDomain inside)
    ((O.ready_iff i _ _).mpr rl)
  apply gluedDefect (σ i) (fun j => W.error (O.evaluation i) s j w) inside nonneg
    (fun j hj hit => pure i s j hj z hit rh)
  intro j hj collar
  have next : j.val + 1 < m := by omega
  have fringe : z ∈ (T.geometry.room s j).fringe :=
    ⟨collar.1, by linarith [(abs_lt.mp collar.2).1], (collar_inward_next T.geometry next collar).2.1.le⟩
  have le : z.re ≤ T.path.referenceLog j z.re := by
    have top : j ≤ T.path.smallestNode := by have := T.path.smallest_last; omega
    have upper := clock.ordered top
    change T.path.referenceLog T.path.smallestNode z.re ≤ _ at upper
    rw [T.path.smallest_log _ (T.geometry.path_start.trans_lt clock.past)] at upper
    linarith [Real.add_one_le_exp z.re]
  apply cutoffCost le _ (cutoff i s j hj z collar rn)
  have small := jump i s j hj z fringe rg late
  rw [nextZeroPrefixJet_of_lt _ _ _ j ⟨j.val + 1, next⟩ rfl, one_mul] at small
  rw [norm_sub_rev]
  unfold error jetError
  rwa [← mul_sub, sub_sub_sub_cancel_right]

#print axioms piecePrices
#print axioms coupledDefect

end JetWeight
end Hilbert16.CleanRoom.Route
