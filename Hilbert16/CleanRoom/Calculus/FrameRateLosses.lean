import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Numerical loss tails of an estimated frame -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} {W : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b W ι}

/-- A frame's ordered pairs share one rate and gap tail at every positive
loss level, with each pair's own baseline thresholds kept.
Source: 03-separation.tex:174–205; 04-calculus.tex:59–72,407–429. -/
def FrameRatePairLosses {G₀ : ∀ e i, PacketEvaluation (Y e).core (A.test i)}
    {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin t),
      PacketEvaluation (Y e).core T → Prop} (B : FrameEstimates A t Y G₀ Good) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (c : ℝ) (H : RateThreshold m), 0 ≤ c ∧ CommonFar A H ∧
    ∀ e e' (src : PacketSourceIndex (B.bounds e').toUniformPacketBounds),
      CrossLossAt (B.bounds e) src
        ⟨(B.bounds e).threshold.comparisons ++ (B.bounds e').threshold.comparisons ++ H.comparisons⟩
        ε c (B.crossJoinWeight e e')

/-- Each member has its numerical self losses on the frame's evaluation
and bounds, with the old baseline kept. -/
def FrameRateSourceLosses {G₀ : ∀ e i, PacketEvaluation (Y e).core (A.test i)}
    (B : FrameEstimates A t Y G₀ (fun _ _ _ _ => True)) : Prop :=
  ∀ e, NumericalSourceLossesOn (B.evaluation e) (B.bounds e)

end Hilbert16.CleanRoom.JointGrowth
