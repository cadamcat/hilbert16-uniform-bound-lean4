import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawSourceRoomReadback
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvanceData
/-! # Read a response on the earlier seed's forward cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Hilbert16.CleanRoom
open scoped Topology
open private continuous_rateGap from Hilbert16.CleanRoom.Calculus.ResponseRateWindow
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A B : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {flags : ∀ i, PacketFlagEvaluation C (B.test i)}

private def thresholdWithSlack (H : RateThreshold m) : RateThreshold m :=
  ⟨H.comparisons.map (fun d => (d.1, d.2 + 1))⟩

private theorem thresholdWithSlack_ready {H : RateThreshold m} {path : FreePath F} {u : ℝ}
    (ready : (thresholdWithSlack H).Ready path u) : H.Ready path u := by
  intro t ht
  have bound := ready (t.1, t.2 + 1) (List.mem_map.mpr ⟨t, ht, rfl⟩)
  linarith

variable {H : RateThreshold m} (advance : FlagSourceStartAdvance seed flags H)

private theorem numericalWithSlack (numerical : CommonFar A H) : CommonFar A (thresholdWithSlack H) := by
  intro t ht
  obtain ⟨d, held, rfl⟩ := List.mem_map.mp ht
  exact numerical d held

private theorem startOnSeedWindow (geometry : SourceFamilyStartAdvance A B H) (i : ι) (u : ℝ)
    (start : (A.test i).workingAnchor - R.backstep ≤ u)
    (ready : (thresholdWithSlack H).Ready (A.test i).path u) :
    (B.test i).workingAnchor - R.backstep ≤ u := by
  by_contra! h
  have near : ∀ᶠ v in 𝓝 u, H.Ready (A.test i).path v := by
    apply (eventually_all_finite H.comparisons.finite_toSet).mpr
    intro e he
    have read := ready (e.1, e.2 + 1) (List.mem_map.mpr ⟨e, he, rfl⟩)
    have strict : e.2 < e.1.eval (A.test i).path u := by linarith
    exact (continuousAt_const.eventually_lt
      (continuous_rateGap _ (geometry.numerical e he)).continuousAt strict).mono (fun _ hv => hv.le)
  obtain ⟨δ, positive, holds⟩ := Metric.eventually_nhds_iff.mp near
  let step := min δ ((B.test i).workingAnchor - R.backstep - u) / 2
  have stepPos : 0 < step := div_pos (lt_min positive (sub_pos.mpr h)) (by norm_num)
  have close : dist (u + step) u < δ := by
    rw [Real.dist_eq, show u + step - u = step by ring, abs_of_pos stepPos]
    dsimp [step]
    linarith [min_le_left δ ((B.test i).workingAnchor - R.backstep - u)]
  have later := geometry.past i (u + step) (by linarith) (holds close)
  dsimp [step] at later
  linarith [min_le_right δ ((B.test i).workingAnchor - R.backstep - u)]

/-- Reuse the evaluated response with the earlier seeds. The estimates
and source losses are those of the actual response. Its coverage now
requires both ready thresholds.
Source: 03-separation.tex:91–112,142–147;
04-calculus.tex:34–77,95–127,223–241. -/
def FlagSourceStartAdvance.response (O : FlagPacketResponse B flags) : FlagPacketResponse A seed :=
  let guard := thresholdWithSlack H
  { O with
    same_inputs := fun i => concatenatePath (advance.sameInputs i) (O.same_inputs i)
    domain_subset := fun i sign j => (O.domain_subset i sign j).trans (advance.inside i sign j)
    side_weight := fun i => (O.side_weight i).trans (advance.sideWeight i)
    side_power := fun i => (O.side_power i).trans (advance.sidePower i)
    epsilon := fun i j => ⟨(O.epsilon i j).1.trans (advance.epsilon i j).le,
      fun h => ((O.epsilon i j).2 h).trans (advance.epsilon i j)⟩
    contours := fun i sign j u later earlier => by
      have middle : ((B.test i).geometry.room sign j).start < u := by
        have moves := Hilbert16.CleanRoom.FlagPacketResponse.workingAnchor_le_of_domain O i
        rw [(O.family.test i).geometry.common_start, (O.family.test i).geometry_backstep] at later
        rw [(B.test i).geometry.common_start, (B.test i).geometry_backstep]
        exact (sub_le_sub_right moves _).trans_lt later
      obtain ⟨good, side⟩ := O.contours i sign j u later middle
      obtain ⟨beforeGood, beforeSide⟩ := advance.contours i sign j u middle earlier
      exact ⟨⟨beforeGood.ge.trans good.1, fun hj => (good.2 hj).trans beforeGood⟩, side.trans beforeSide⟩
    side_defining := fun i sign j z present =>
      (O.side_defining i sign j z present).trans (advance.defining i sign j z (O.domain_subset i sign j present))
    cutoff_overlap := fun i c word z evaluated present =>
      (O.cutoff_overlap i c word z evaluated (advance.cutoffDomain i c present)).trans
        (congrFun (advance.cutoffJet i c word) z)
    threshold := ⟨guard.comparisons ++ O.threshold.comparisons⟩
    threshold_expressions := fun e he => by
      rcases List.mem_append.mp he with first | second
      · exact (numericalWithSlack advance.numerical).expressions e first
      · obtain ⟨d, held, same⟩ := O.threshold_expressions e second
        obtain ⟨t, paid, removes⟩ := advance.sourceComparisons d held
        exact ⟨t, paid, same.trans removes⟩
    seed_coverage := fun i z held => by
      obtain ⟨left, right⟩ := (RateThreshold.ready_append guard O.threshold).mp held.2
      exact O.seed_coverage i z ⟨startOnSeedWindow advance.toSourceFamilyStartAdvance i z.re held.1 left,
        RateThreshold.ready_congr (advance.sameInputs i).2.1 (advance.sameInputs i).2.2.2.2.1 right⟩
    retained_threshold_expressions := fun e he => by
      obtain ⟨d, held, same⟩ := advance.retainedComparisons e he
      obtain ⟨t, paid, read⟩ := O.retained_threshold_expressions d held
      exact ⟨t, paid, same.trans read⟩
    family_threshold_expressions := fun e he => by
      obtain ⟨d, held, same⟩ := O.family_threshold_expressions e he
      obtain ⟨t, paid, read⟩ := advance.sourceComparisons d held
      exact ⟨t, paid, same.trans read⟩
    family_ready := fun i u ready => advance.familyReady i u (O.family_ready i u ready)
    family_logarithm := fun i sign j z present =>
      (O.family_logarithm i sign j z present).trans (advance.logarithm i sign j z (O.domain_subset i sign j present))
    full_forward_ray := fun i u start ready sign => by
      obtain ⟨left, right⟩ := (RateThreshold.ready_append guard O.threshold).mp ready
      exact O.full_forward_ray i u (advance.past i u start (thresholdWithSlack_ready left))
        (RateThreshold.ready_congr (advance.sameInputs i).2.1 (advance.sameInputs i).2.2.2.2.1 right) sign
    lifts := fun i sign j => (O.lifts i sign j).trans (advance.lifts i sign j) }

/-- At an advance which keeps the threshold, the response on the advanced family is at the forward targets of the
original family for a common far threshold: the advance's threshold with one unit of slack beside the old far
threshold. Source: 03-separation.tex:91–112,142–147; 04-calculus.tex:46–77,101–122. -/
theorem FlagSourceStartAdvance.response_targets (same : B.threshold = A.threshold) (O : FlagPacketResponse B flags)
    {far : RateThreshold m} (common : CommonFar B far) (old : ResponseAtTargets O far) :
    ∃ far' : RateThreshold m, CommonFar A far' ∧ ResponseAtTargets (advance.response O) far' := by
  refine ⟨⟨(thresholdWithSlack H).comparisons ++ far.comparisons⟩, fun e he => ?_, fun i z target => ?_⟩
  · rcases List.mem_append.mp he with first | second
    · exact numericalWithSlack advance.numerical e first
    · exact common e second
  · obtain ⟨cut, rate, ready⟩ := target
    obtain ⟨slack, readyFar⟩ := (RateThreshold.ready_append (thresholdWithSlack H) far).mp ready
    have log := (advance.sameInputs i).2.1
    have anchor := (advance.sameInputs i).2.2.2.2.1
    have targetB : ForwardTarget B far i z := by
      refine ⟨startOnSeedWindow advance.toSourceFamilyStartAdvance i z.re cut slack, fun e he gap => ?_,
        RateThreshold.ready_congr log anchor readyFar⟩
      rw [same] at he
      rw [← RateExpression.eval_congr log anchor e.1 z.re]
      exact rate e he gap
    obtain ⟨starts, readyO⟩ := old i z targetB
    exact ⟨fun past => starts (advance.past i z.re past (thresholdWithSlack_ready slack)), readyO⟩

/-- The response on the advanced family keeps the source losses of the actual response. -/
theorem FlagSourceStartAdvance.response_losses (O : FlagPacketResponse B flags) (losses : ResponseSourceLosses O) :
    ResponseSourceLosses (advance.response O) :=
  losses

#print axioms FlagSourceStartAdvance.response
#print axioms FlagSourceStartAdvance.response_targets
#print axioms FlagSourceStartAdvance.response_losses
end Hilbert16.CleanRoom.JointGrowth
