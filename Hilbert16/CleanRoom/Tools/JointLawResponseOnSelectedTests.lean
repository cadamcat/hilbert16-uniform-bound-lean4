import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
/-! # Joint responses on their specified common tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C}
  {R W : PacketRequest m n k b} {ι : Type}
  {A T : ControlledPacketTests F b W ι}
  {seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i)}

/-- A joint response with its common tests specified. Keep this witness
when a later restriction depends on the selected family's actual rooms.
Sources: 03-separation.tex:91–112,142–172; 04-calculus.tex:46–77,95–127. -/
def JointResponseOn (A T : ControlledPacketTests F b W ι) (Y : Fin t → FrameAtom C)
    (seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i)) (far : RateThreshold m)
    (R : PacketRequest m n k b) (G : Fin t → PacketRequest m n k b → ℝ) : Prop :=
  ∃ (E : ∀ e i, PacketEvaluation (Y e).core (T.test i))
    (J : FrameEstimates T t Y E (fun _ _ _ _ => True)) (O : ∀ e, FlagPacketResponse A (seed e)),
    (∀ e, (O e).family = T ∧ HEq (O e).evaluation (J.evaluation e) ∧ HEq (O e).bounds (J.bounds e) ∧
      ResponseAtTargets (O e) far ∧ ResponseSourceLosses (O e)) ∧
    (∀ i u, (A.test i).workingAnchor - W.backstep ≤ u → RateReady A.threshold (A.test i).path u →
      far.Ready (A.test i).path u → J.commonThreshold.Ready (T.test i).path u) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (c : ℝ) (H : RateThreshold m), 0 ≤ c ∧ CommonFar A H ∧
      ∀ e e' (src : PacketSourceIndex (J.bounds e').toUniformPacketBounds),
        NumericalCrossLossAt (J.bounds e).toUniformPacketBounds (J.bounds e).fixedSourceLossData src
          ⟨(J.bounds e).threshold.comparisons ++ (J.bounds e').threshold.comparisons ++ H.comparisons⟩ ε c
          (J.crossJoinWeight e e')) ∧ GrowthOn R G J.evaluation

theorem JointResponse.on_iff_exists {far : RateThreshold m}
    {G : Fin t → PacketRequest m n k b → ℝ} :
    JointResponse A Y seed far R G ↔ ∃ U, JointResponseOn A U Y seed far R G := by
  rfl

#print axioms JointResponse.on_iff_exists
end Hilbert16.CleanRoom.JointGrowth
