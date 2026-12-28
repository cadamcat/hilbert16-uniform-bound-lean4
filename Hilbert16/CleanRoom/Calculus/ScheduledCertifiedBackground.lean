import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorAvailability
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
/-! # The background domains of selected histories

The first state records the working request of the family. Its
ordinary box lies in the background domains of all listed items.
At a later request the measured selector uses this same occurrence
to keep the caller's room whenever its ordinary requirements fit.
Source: `03-separation.tex:91–112,132–147,191–205`,
`04-calculus.tex:46–53,141–158,223–231`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.ScheduledNativePlan

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out K : PacketCore Tag F n b} {carrier : FamilyCarrier K}
  {growth : PacketRequest m n k b → ℝ} {near : Set (ComplexSpace n)} {ctx : PacketData C}
  {P : ScheduledScalarData carrier Out growth} {R : PacketRequest m n k b} {rate : ℝ}
  (B : ScheduledNativePlan ctx P near) (advance : ScheduledNativeState.Continues ctx P)

theorem selectedOccurrence (A : SelectedHistoryFamily (B.supply advance) rate R) :
    ∃ a : P.Answer, P.working a = R := by
  let h : ScheduledNativeState ctx P := A.history 0
  exact ⟨h.answer, h.working.symm.trans (A.request 0)⟩

theorem selectedBackground (A : SelectedHistoryFamily (B.supply advance) rate R) :
    BackgroundRoomFits Out (PacketRequest.empty R.ordinary) R := by
  obtain ⟨a, rfl⟩ := B.selectedOccurrence advance A
  exact P.background a

theorem selectedBackgroundLater (service : P.ItemContinuation)
    (A : SelectedHistoryFamily (B.supply advance) rate R) :
    ∀ Q, LaterRequestExtension R Q → HeldDemandsKept R Q →
      OrdinaryRoomFits Out (R.withRoom Q.ordinary) Q → BackgroundRoomFits Out (R.withRoom Q.ordinary) Q := by
  obtain ⟨a, rfl⟩ := B.selectedOccurrence advance A
  exact service.backgroundLater a

#print axioms selectedBackground
#print axioms selectedBackgroundLater

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.ScheduledNativePlan
