import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.SelectedBoundedBandReads
/-! # The angular response at a carried family -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

/-- An angular family carried by the selected working datum has both the angular bounds and the
cleaned transitions on the same reply. Both estimates keep the original input and retained joins.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,197–205,494–605`. -/
theorem RepliesAfterUsing.on_boundedFamily {Q R : PacketRequest m n k b}
    {cut : CleanupTruncations C R} {lead : ℝ} (reply : RepliesAfterUsing .bounded D S mark Q R cut lead)
    (full : FullForwardData D) {ι : Type} (A : ControlledPacketTests F b (D.plan Q).working ι)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)) {controls : FamilyControls m}
    (within : A.WithinWindowControls controls) (admission : D.Admits Q A)
    (marks : ∀ i, (seed i).lift = mark (A.test i).path.freeLog)
    (rates : ∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) :
    ∃ O : FlagPacketResponse A seed,
      O.KeepsJoins ∧ TargetAngularPacketBoundsAfter R lead O (some lead) ∧ TargetCleanedTransitionsAfter cut lead O := by
  have room := S.rooms.selected_angular Q ι A admission seed
  obtain ⟨taylor, _, _⟩ := within.jets
  obtain ⟨O, keeps, _, _, _, _, _, _, bounds, cleaned⟩ :=
    reply ι A seed (full.covers Q A) admission.1 admission.2.1 ⟨controls, within⟩ marks A.cap_control room taylor rates
  exact ⟨O, keeps, bounds, cleaned⟩

end Hilbert16.CleanRoom
