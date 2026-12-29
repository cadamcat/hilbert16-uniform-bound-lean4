import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Availability
import Hilbert16.OrdinaryPacketPackages.Pending.AffineRebase
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
/-! # A common family and join reserve under an ordinary affine change -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b c : Space n}
  (L : Space n ≃L[ℝ] Space n) {C C' : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {E' : ∀ i, PacketEvaluation C' (A.test i)}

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

end Hilbert16.OrdinaryPacketPackages
