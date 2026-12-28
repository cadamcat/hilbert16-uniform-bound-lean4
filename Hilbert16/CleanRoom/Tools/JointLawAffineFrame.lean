import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawAffineLoss
import Hilbert16.OrdinaryPacketPackages.Affine.Availability
import Hilbert16.OrdinaryPacketPackages.Affine.Bounds
import Hilbert16.OrdinaryPacketPackages.Affine.Coefficients
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.DifferentiatedData
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Growth
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
import Hilbert16.OrdinaryPacketPackages.Affine.LabelGrowth
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-! # A common family and join reserve under an ordinary affine change -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b c : Space n}
  (L : Space n ≃L[ℝ] Space n) {C C' : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {E' : ∀ i, PacketEvaluation C' (A.test i)}

/-- The extra constant of the affine word expansion is uniform over the two source lists. -/
theorem pull_fixedCrossLossEvent (B : DifferentiatedPacketBounds A E)
    (B' : DifferentiatedPacketBounds A E') {w : ℝ}
    (old : FixedCrossLossEvent B.toUniformPacketBounds B.fixedSourceLossData
      B'.toUniformPacketBounds w) :
    FixedCrossLossEvent (pullBounds b c L B).toUniformPacketBounds
      (pullBounds b c L B).fixedSourceLossData (pullBounds b c L B').toUniformPacketBounds w := by
  intro ε hε
  obtain ⟨K₀, H₀, expr, tail⟩ := old ε hε
  let δ := Real.log (coeffBound L (pullRequest b c L R).derivatives)
  have delta : 0 ≤ δ := Real.log_nonneg (one_le_coeffBound L _)
  refine ⟨K₀ + δ, H₀, expr, ?_⟩
  intro K H hK hH
  have Kge : K₀ ≤ K - δ := by linarith
  obtain ⟨Knn, losses⟩ := tail (K - δ) H Kge hH
  refine ⟨by linarith, fun left right src => ?_⟩
  have leftOld : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons :=
    fun e he => left e (List.mem_append_left _ he)
  have rightOld : ∀ e ∈ B'.threshold.comparisons, e ∈ H.comparisons :=
    fun e he => right e (List.mem_append_left _ he)
  have pulled := pull_numericalCrossLossAt L B B' src hε.le Knn
    (losses leftOld rightOld (oldIndex b c L src))
  simpa only [show K - δ + Real.log (coeffBound L (pullRequest b c L R).derivatives) = K from
    sub_add_cancel K δ] using pulled

/-- The affine source index has the same join, reserve, precision and lower cost. -/
theorem pull_crossJoinRoom (B : DifferentiatedPacketBounds A E) {w : ℝ}
    (old : ∀ (src : PacketSourceIndex B.toUniformPacketBounds) j,
      src.term.mechanism.joinIndex = some j →
        w * (A.test src.member).geometry.constant * (A.test src.member).geometry.epsilon j ≤
          B.joinReserve * (src.term.precision * src.term.costLower))
    (src : PacketSourceIndex (pullBounds b c L B).toUniformPacketBounds) j
    (hj : src.term.mechanism.joinIndex = some j) :
    w * ((pullControlled b c L A).test src.member).geometry.constant *
        ((pullControlled b c L A).test src.member).geometry.epsilon j ≤
      (pullBounds b c L B).joinReserve * (src.term.precision * src.term.costLower) :=
  old (oldIndex b c L src) j ((oldIndex_joinIndex b c L src).symm.trans hj)

/-- Pull a frame member through the same map as its context. -/
def affineFrameAtom (Y : FrameAtom C) : FrameAtom (affineCore b c L C) where
  core := affineCore b c L Y.core
  backgroundAtlas_frame := congrArg (fun A l => affineAtlas b c L (A l)) Y.backgroundAtlas_frame
  background_frame := congrArg (fun A sign j l => affinePull b c L (A sign j l)) Y.background_frame
  logarithm_frame := congrArg (fun A sign j l => affinePull b c L (A sign j l)) Y.logarithm_frame
  realLift_frame := congrArg (fun f => f ∘ affinePacketInput k b c L) Y.realLift_frame
  freeDomain_frame := Y.freeDomain_frame

/-- A safe column of a bound remains safe after expansion of the ordinary derivatives. -/
theorem pull_safeColumn (B : DifferentiatedPacketBounds A E) (i : ι) (u : ℝ)
    (safe : SafeColumn (E i) B.threshold B.constant u) :
    SafeColumn (pullEvaluation b c L (E i)) (pullBounds b c L B).threshold
      (pullBounds b c L B).constant u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign j α word hw z hz hzu hr hdemand
    exact logPlusNorm_expand_absorb_zero L _ word z B.constant_positive
      (one_le_scale_of_floor A i hz hr.2) (max_wordMass_le L hw)
      (add_log_le_pulledConstant L _ B.constant_positive) fun σ hσ =>
        safe.growth sign j α _ (mem_derivatives_of_pull b c L hw hσ) z hz hzu
          ⟨hr.1, (withLogFloor_ready hr.2).1⟩ hdemand
  · intro sign j h α hexc word hw z hc hd hr hdemand hwin
    exact logPlusNorm_expand_absorb_zero L _ word z B.constant_positive
      (one_le_scale_of_floor A i (entering_belowSide _ h hc hd) hr.2) (max_wordMass_le L hw)
      (add_log_le_pulledConstant L _ B.constant_positive) fun σ hσ =>
        safe.entering sign j h α hexc _ (mem_derivatives_of_pull b c L hw hσ) z hc hd
          ⟨hr.1, (withLogFloor_ready hr.2).1⟩ hdemand hwin
  · intro sign j α l hl word hw z hz hzu hr hdemand
    exact logPlusNorm_expand_absorb_zero L _ word z B.constant_positive
      (one_le_scale_of_floor A i hz hr.2) (max_wordMass_le L hw)
      (add_log_le_pulledConstant L _ B.constant_positive) fun σ hσ =>
        safe.background_growth sign j α l hl _ (mem_derivatives_of_pull b c L hw hσ) z hz hzu
          ⟨hr.1, (withLogFloor_ready hr.2).1⟩ hdemand
  · intro sign j h α l hl hexc word hw z hc hd hr hdemand hwin
    exact logPlusNorm_expand_absorb_zero L _ word z B.constant_positive
      (one_le_scale_of_floor A i (entering_belowSide _ h hc hd) hr.2) (max_wordMass_le L hw)
      (add_log_le_pulledConstant L _ B.constant_positive) fun σ hσ =>
        safe.background_entering sign j h α l hl hexc _ (mem_derivatives_of_pull b c L hw hσ) z hc hd
          ⟨hr.1, (withLogFloor_ready hr.2).1⟩ hdemand hwin

/-- Affine transport of every member of a joint frame on one common family. -/
def pullFrameEstimates {Y : Fin s → FrameAtom C}
    {seed : ∀ e i, PacketEvaluation (Y e).core (A.test i)}
    (J : FrameEstimates A s Y seed (fun _ _ _ _ => True)) :
    FrameEstimates (pullControlled b c L A) s (fun e => affineFrameAtom L (Y e))
      (fun e i => pullEvaluation b c L (seed e i)) (fun _ _ _ _ => True) where
  evaluation e i := pullEvaluation b c L (J.evaluation e i)
  same_lifts := J.same_lifts
  good_evaluation _ _ := trivial
  growthBound e S := pulledGrowth c L S (J.growthBound e (pushRequest b c L S))
  growth e S hS := pullLabelGrowth b c L
    (J.growth e _ ((pushRequest_refines hS).trans (push_pull_refines R)))
  bounds e := pullBounds b c L (J.bounds e)
  commonThreshold := withLogFloor J.commonThreshold (logFloor A)
  common_threshold_expressions := withLogFloor_expressions J.common_threshold_expressions
    A.logarithm_comparisons
  common_comparisons_diverge := floor_comparisons_diverge A J.common_comparisons_diverge
  bounds_ready e i u hu := by
    have ⟨core, floors⟩ := withLogFloor_ready hu
    intro comparison hc
    rcases List.mem_append.mp hc with left | right
    · exact J.bounds_ready e i u core comparison left
    · exact hu comparison (List.mem_append_right _ right)
  crossJoinWeight := J.crossJoinWeight
  crossJoinWeight_nonnegative := J.crossJoinWeight_nonnegative
  cross_loss e e' := pull_fixedCrossLossEvent L (J.bounds e) (J.bounds e') (J.cross_loss e e')
  cross_join_room e e' := pull_crossJoinRoom L (J.bounds e') (J.cross_join_room e e')
  common_join_room := by
    obtain ⟨w, hw, upper, room⟩ := J.common_join_room
    exact ⟨w, hw, upper, fun e => pull_crossJoinRoom L (J.bounds e) (room e)⟩
  common_safe_columns i a starts ready := by
    obtain ⟨u, inWindow, safe⟩ := J.common_safe_columns i a starts
      (fun u hu => (withLogFloor_ready (ready u hu)).1)
    exact ⟨u, inWindow, fun e => pull_safeColumn L (J.bounds e) i u (safe e)⟩

#print axioms pull_fixedCrossLossEvent
#print axioms pull_crossJoinRoom
#print axioms pullFrameEstimates

end Hilbert16.OrdinaryPacketPackages
