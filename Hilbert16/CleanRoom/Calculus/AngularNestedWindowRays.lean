import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPrescribedWindowRays
import Hilbert16.CleanRoom.Calculus.AngularSelectedWindowAngles
import Hilbert16.CleanRoom.Calculus.PreparedWindowGeometry
import Hilbert16.CleanRoom.Calculus.SelectedRoomWeightTail
import Hilbert16.CleanRoom.Calculus.SuccessorDelaysTail
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawPaidCommonJoinSupports
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.RequestRooms.AngularRooms
/-! # Nested rooms at prescribed working angles

A side margin and a thinner unheld angle allow the prescribed rays to
be cut inside the earlier bands. The same paths, lifted marks and
strips are used throughout; the extra cut does not cost another lead.
Source: 02-flags.tex:581–634,659–697; 03-separation.tex:91–112,142–147.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {V : ServedChart C} {near : Set (ComplexSpace n)}

set_option maxHeartbeats 5500000 in
/-- The selected rays with a side margin fit inside the old domains
once their unheld angles are at most half the old ones. -/
theorem WindowTrackedPath.exists_nested_retained_tail_at_vector {history weight : ℝ}
    (history0 : 0 ≤ history) {A : ControlledPacketTests F b R ℕ}
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)} (T : WindowTrackedPath V near A O box)
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j)
    (serve : WindowRaySamplesAtAngles V near W angle history weight A O box)
    (forward : A.UniformClockFreeThresholds) (far : Tendsto (fun i => (A.test i).workingAnchor) atTop atTop)
    (E : ∀ i, PacketFlagEvaluation C (A.test i)) (lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog)
    {K : ℝ} (low : 2 ≤ K) (high : K ≤ V.power) {joins : Finset (Fin m)}
    (closedBefore : ∀ i j : Fin m, i ≤ j → j ∈ joins → i ∈ joins)
    (held : ∀ i j, j ∈ joins → angle j = (A.test i).geometry.epsilon j)
    (narrow : ∀ i j, j ∉ joins → 2 * angle j ≤ (A.test i).geometry.epsilon j)
    (weightMargin : ∀ i, (A.test i).geometry.sideWeight + 1 ≤ weight)
    (power : ∀ i, K ≤ (A.test i).geometry.sidePower) (wait : ℝ) :
    ∃ (N : ℕ) (B : ControlledPacketTests F b W ℕ) (seed : ∀ i, PacketFlagEvaluation C (B.test i)),
      let ix (i : ℕ) := i + N
      LaterTests joins (A.reindex ix) (fun i => E (ix i)) B seed (max wait 0 + history + W.backstep + 3) ∧
      WindowTrackedPath V near B (O.reindex ix) box ∧ B.InAngularRooms ∧ CommonFar B B.threshold ∧
      Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧
      (∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((A.test (ix i)).geometry.room sign j).domain) ∧
      (∀ i sign j, j ∈ joins → ((B.test i).geometry.room sign j).collar ⊆ ((A.test (ix i)).geometry.room sign j).collar) ∧
      ∀ i, (B.test i).path = (A.test (ix i)).path ∧
        (A.test (ix i)).geometry.commonStart + wait ≤ (B.test i).geometry.commonStart ∧
        (B.test i).geometry.sidePower = K ∧ (B.test i).geometry.epsilon = angle ∧
        (B.test i).geometry.sideWeight = weight := by
  dsimp only
  obtain ⟨N, idx, A', flags, indices, tests, tracked, angular, rates, taylor, collars, sides, shape⟩ :=
    T.exists_paid_retained_tail_at_vector history0 angle angle0 serve forward far E lifts low high closedBefore held wait
  have indicesEq : idx = fun i => i + N := funext indices
  subst idx
  let old := A.reindex (fun i => i + N)
  have oldForward := uniformClockFree_tail forward (fun i => Nat.le_add_right i N)
  have oldFar : Tendsto (fun i => (old.test i).workingAnchor) atTop atTop := far.comp (tendsto_add_atTop_nat N)
  have same : SameFrame C C := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨M, B, seed, later, angularB, readback, inside, kept, collarWidths, facts⟩ :=
    tests.exists_cut_inside_on_tail_withWeight same angular oldForward oldFar
      (fun i => (weightMargin (i + N)).trans_eq (shape i).2.2.2.2.symm)
      (fun i => (shape i).2.2.1.trans_le (power (i + N))) sides collars
      (fun i j hj => by rw [(shape i).2.2.2.1]; exact narrow (i + N) j hj)
  have idxAssoc : (fun i : ℕ => i + M + N) = fun i => i + (M + N) := funext fun _ => Nat.add_assoc _ _ _
  have laterCut (i : ℕ) : (A'.test (i + M)).workingAnchor - W.backstep ≤ (B.test i).workingAnchor - W.backstep :=
    sub_le_sub_right (kept i).2.1 _
  have earlierStart (i : ℕ) : (A'.test (i + M)).geometry.commonStart ≤ (B.test i).geometry.commonStart := by
    rw [(A'.test (i + M)).geometry_backstep, (B.test i).geometry_backstep]
    exact laterCut i
  have taylorB : Nonempty (OrdinaryTaylorControl B W.taylorOrder) := by
    obtain ⟨control⟩ := taylor
    exact ⟨{
      constant := control.constant
      constant_positive := control.constant_positive
      smallJets := control.smallJets
      real_jet_bound := fun i j a ha u hu hf => by
        rw [(facts i).2.2.1] at hu ⊢
        exact control.real_jet_bound (i + M) j a ha u hu ((laterCut i).trans hf)
      positive_jet_small := fun L i j a ha hM u hu hf hL => by
        rw [(facts i).2.2.1] at hu ⊢
        rw [(facts i).2.1] at hL
        exact control.positive_jet_small L (i + M) j a ha hM u hu ((laterCut i).trans hf) hL
      comparison := fun i sign band j u v here hf => by
        rw [(facts i).2.2.1]
        exact control.comparison (i + M) sign band j u v (readback.domains i sign band here) ((laterCut i).trans hf) }⟩
  have ratesB : CommonFar B B.threshold := fun e used =>
    rates e (readback.threshold ▸ used)
  refine ⟨M + N, B, seed, ?_, ?_, angularB, ratesB, taylorB, ?_, ?_, ?_⟩
  · let continued (k : ℕ → ℕ) :=
      LaterTests joins (A.reindex k) (fun i => E (k i)) B seed (max wait 0 + history + W.backstep + 3)
    change continued (fun i => i + (M + N))
    rw [← idxAssoc]
    exact ⟨later.path, later.starts, fun i => by
      have bound := later.anchors i
      change (B.test i).workingAnchor ≤ (A.test (i + M + N)).workingAnchor +
        ((max wait 0 + history + W.backstep + 3) + 0) at bound
      rw [add_zero] at bound
      exact bound,
      later.lifts, later.angles, later.contours⟩
  · rw [← idxAssoc]
    refine (tracked.reindex (fun i => i + M)).of_later
      (fun i => (facts i).2.1) (fun i => ?_) laterCut
    rw [(facts i).2.2.1]
    exact tracked.ordinary (i + M)
  · intro i sign j
    rw [← Nat.add_assoc]
    exact inside i sign j
  · intro i sign j used z hz
    rw [← Nat.add_assoc]
    apply BandRoom.mem_collar_of_past_of_margin
    · exact (inside i sign j hz.1).1
    have past : (B.test i).geometry.commonStart < z.re :=
      ((B.test i).geometry.common_start sign j).symm.trans_lt hz.1.1
    have contour : ((B.test i).geometry.room sign j).good z.re =
        ((A.test (i + M + N)).geometry.room sign j).good z.re :=
      later.contours i sign j used z.re past
    rw [← contour]
    exact hz.2.trans_le (by rw [collarWidths i sign j]; exact collars (i + M) sign j used _ ((earlierStart i).trans_lt past))
  · intro i
    rw [← Nat.add_assoc]
    exact ⟨(facts i).2.1.trans (shape (i + M)).1, (shape (i + M)).2.1.trans (earlierStart i),
      (facts i).1.trans (shape (i + M)).2.2.1, (kept i).2.2.2.1.trans (shape (i + M)).2.2.2.1,
      (facts i).2.2.2.trans (shape (i + M)).2.2.2.2⟩

#print axioms WindowTrackedPath.exists_nested_retained_tail_at_vector

end Hilbert16.CleanRoom.JointGrowth
