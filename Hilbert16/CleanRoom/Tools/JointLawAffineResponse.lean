import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawAffineForward
import Hilbert16.CleanRoom.Tools.JointLawAffineFrame
import Hilbert16.CleanRoom.Tools.JointLawAffineLoss
import Hilbert16.OrdinaryPacketPackages.Affine.Availability
import Hilbert16.OrdinaryPacketPackages.Affine.Bounds
import Hilbert16.OrdinaryPacketPackages.Affine.Coefficients
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.DifferentiatedData
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Growth
import Hilbert16.OrdinaryPacketPackages.Affine.LabelGrowth
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Responses
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-! # The common response transported on an affine family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b c : Space n}
  (L : Space n ≃L[ℝ] Space n) {C : PacketCore Tag F n b}
  {W : PacketRequest m n k b} {R : PacketRequest m n k c} {ι : Type}
  {A : ControlledPacketTests F c (pullRequest b c L W) ι}
  {Y : Fin s → FrameAtom C}
  {seed : ∀ e i, PacketFlagEvaluation (affineCore b c L (Y e).core) (A.test i)}

private theorem push_overlay {S : PacketRequest m n k c}
    (h : S.Refines (R.frameOverlay (pullRequest b c L W))) :
    (pushRequest b c L S).Refines ((pushRequest b c L R).frameOverlay W) := by
  have pushed : (pushRequest b c L S).Refines
      (pushRequest b c L (R.frameOverlay (pullRequest b c L W))) := pushRequest_refines h
  have room := push_pull_refines (b := b) (c := c) (L := L) W
  exact ⟨pushed.1, pushed.2.1, pushed.2.2.1, pushed.2.2.2.1,
    pushed.2.2.2.2.1, pushed.2.2.2.2.2.1, pushed.2.2.2.2.2.2.1,
    pushed.2.2.2.2.2.2.2.1, pushed.2.2.2.2.2.2.2.2.1, pushed.2.2.2.2.2.2.2.2.2.1,
    pushed.2.2.2.2.2.2.2.2.2.2.1,
    room.2.2.2.2.2.2.2.2.2.2.2.1.trans pushed.2.2.2.2.2.2.2.2.2.2.2.1,
    room.2.2.2.2.2.2.2.2.2.2.2.2.1.trans pushed.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun S hS => room.2.2.2.2.2.2.2.2.2.2.2.2.2 S
      (pushed.2.2.2.2.2.2.2.2.2.2.2.2.2 S hS)⟩

private theorem pull_aligned {K : PacketCore Tag F n b} {T : ControlledPacketTests F b W ι}
    {flags : ∀ i, PacketFlagEvaluation (affineCore b c L K) (A.test i)}
    (O : FlagPacketResponse (pushControlled b c L A) (fun i => pushFlagEvaluation b c L (flags i)))
    {E : ∀ i, PacketEvaluation K (T.test i)} {B : DifferentiatedPacketBounds T E}
    (family : O.family = T) (evaluation : HEq O.evaluation E) (bounds : HEq O.bounds B) :
    (pullResponse b c L O).family = pullControlled b c L T ∧
      HEq (pullResponse b c L O).evaluation (fun i => pullEvaluation b c L (E i)) ∧
      HEq (pullResponse b c L O).bounds (pullBounds b c L B) := by
  subst T
  cases evaluation
  cases bounds
  exact ⟨rfl, HEq.rfl, HEq.rfl⟩

/-- Carry one old joint response, preserving the common column and every pair's paid reserve. -/
theorem pull_jointResponse {far : RateThreshold m} {G : Fin s → PacketRequest m n k b → ℝ}
    (anchor : Fin s)
    (numerical : CommonFar (pushControlled b c L A) far)
    (response : JointResponse (pushControlled b c L A) Y
      (fun e i => pushFlagEvaluation b c L (seed e i)) far (pushRequest b c L R) G) :
    ∃ far' : RateThreshold m, CommonFar A far' ∧ JointResponse A
      (fun e => affineFrameAtom L (Y e)) seed far' R
        (fun e S => pulledGrowth c L S (G e (pushRequest b c L S))) := by
  obtain ⟨T, E, J, O, member, ready, cross, growth⟩ := response
  let J' := pullFrameEstimates (c := c) L J
  let O' e := pullResponse b c L (O e)
  let H := withLogFloor far (logFloor T)
  refine ⟨H, commonFar_withLogFloor numerical _, _, _, J', O', ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨family, evaluation, bounds, targets, losses⟩ := member e
    obtain ⟨family', evaluation', bounds'⟩ := pull_aligned L (O e) family evaluation bounds
    refine ⟨family', evaluation', bounds', ?_, pull_responseSourceLosses L (O e) losses⟩
    change ResponseAtTargets (pullResponse b c L (O e)) (withLogFloor far (logFloor T))
    rw [← family]
    exact pull_responseAtTargets L (O e) targets
  · intro i u starts inequalities far'
    have base := ready i u starts inequalities (withLogFloor_ready far').1
    have same := (O anchor).same_inputs i
    rw [(member anchor).1] at same
    intro comparison he
    rcases List.mem_append.mp he with left | right
    · exact base comparison left
    · exact (RateThreshold.ready_congr same.2.1 same.2.2.2.2.1 far') comparison
        (List.mem_append_right _ right)
  · intro ε hε
    obtain ⟨K, cut, Kpos, cutFar, loss⟩ := cross ε hε
    let δ := Real.log (coeffBound L (pullRequest b c L W).derivatives)
    have delta : 0 ≤ δ := Real.log_nonneg (one_le_coeffBound L _)
    refine ⟨K + δ, cut, add_nonneg Kpos delta, cutFar, fun e e' src => ?_⟩
    have atSource := pull_numericalCrossLossAt L (J.bounds e) (J.bounds e') src hε.le Kpos
      (loss e e' (oldIndex b c L src))
    have fits (comparison) (he : comparison ∈ (J.bounds e).threshold.comparisons ++
        (J.bounds e').threshold.comparisons ++ cut.comparisons) :
        comparison ∈ (J'.bounds e).threshold.comparisons ++
          (J'.bounds e').threshold.comparisons ++ cut.comparisons := by
      rcases List.mem_append.mp he with he | last
      · rcases List.mem_append.mp he with first | second
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ first))
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ second))
      · exact List.mem_append_right _ last
    exact ⟨fun hn z hz hr => atSource.1 hn z hz fun e he => hr e (fits e he),
      fun j hj z hz hr => atSource.2 j hj z hz fun e he => hr e (fits e he)⟩
  · intro e S hS
    exact pullLabelGrowth b c L (growth e _ (push_overlay L hS))

#print axioms pull_jointResponse

end Hilbert16.CleanRoom.JointGrowth
