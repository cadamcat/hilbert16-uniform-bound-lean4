import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.WindowLowerAdmission
/-! # The angular response at a reserved sheet trial -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {R Q : PacketRequest m n k b}
  {D : PacketData K} {supply : RoomComplexPathSupply K D}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
  {n₀ : ℕ} {b₀ : Space n₀} {R₀ : PacketRequest m n₀ k b₀}
  {ι : Type} {A : ControlledPacketTests F b₀ R₀ ι}
  {room : Set (ComplexSpace n)} {order : ℕ} {X : WindowFrameTrials C room order A}
  {power lead : ℝ}

/-- Read the native cleaned transitions on the literal working tests of the
selected earlier admission, at the same path marks as the sheet trials.
Source: `03-separation.tex:91–147`; `04-calculus.tex:42–77,494–537,839–869`. -/
theorem WindowFrameServing.exists_cleaned_reply_of_admission
    (S : WindowFrameServing C mark power (D.plan Q).working X)
    (reply : RepliesAfterUsing .bounded D supply mark Q R (sourceCleanupCut K R) lead)
    (full : FullForwardData D) (floor : FloorAfterStarts S.actual)
    (admitted : D.Admits Q S.actual)
    (seed : ∀ i, PacketFlagEvaluation K (S.actual.test i))
    (same : ∀ i, (seed i).lift = (S.seed i).lift) :
    ∃ O : FlagPacketResponse S.actual seed, O.KeepsJoins ∧
      TargetCleanedTransitionsAfter (sourceCleanupCut K R) lead O := by
  obtain ⟨controls, within⟩ :=
    ControlledPacketTests.exists_windowControls S.angular admitted.2.1.tuned floor S.buffers S.taylor
  have marks (i : ι) : (seed i).lift = mark (S.actual.test i).path.freeLog :=
    (same i).trans ((S.lifts i).trans (congrArg mark (S.free_log i)).symm)
  obtain ⟨taylor, _, _⟩ := within.jets
  have room := supply.rooms.selected_angular Q ι S.actual admitted seed
  obtain ⟨O, keeps, _, _, _, _, _, _, _, clean⟩ :=
    reply ι S.actual seed (full.covers Q S.actual) S.angular admitted.2.1 ⟨controls, within⟩
      marks S.actual.cap_control room taylor S.threshold_rateGap
  exact ⟨O, keeps, clean⟩

end Hilbert16.CleanRoom
