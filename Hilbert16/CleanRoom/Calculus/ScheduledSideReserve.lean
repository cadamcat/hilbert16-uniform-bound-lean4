import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledAdmissionFloor
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledSideReply
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # A prescribed reserve on the selected gap family

A longer admission supplies the same literal reading at the
working cut. The extra room pays for further frame trials.
Source: `03-separation.tex:91–112,142–147`, `04-calculus.tex:46–77,795–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.RateFamilyPreparation Hilbert16.CleanRoom.RateFamily

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} {D : PreparedListAnswerData V Y g}

set_option maxHeartbeats 1400000 in
theorem gapCutoffsWithReserve (shape : ∀ e R Q, R.SameGrowthShape Q → g e R = g e Q)
    (e : Fin v) (x : D.Answer) (active : D.On x univ)
    (O : OrdinaryRoom n b) (inside : O.larger ⊆ ((D.working x).member e).ordinary.larger)
    {angles : Fin m → ℝ} (low : ∀ j, 0 < angles j) (w : ℝ)
    {reserve : ℝ} (pos : 0 ≤ reserve) (enough : D.reserve x ≤ reserve) :
    let Z := ((((D.working x).member e).lowerAngles angles low).withRoom O).raiseSideWeight w
    ∃ cuts : WorkingCuts (Y e).core Z,
      ∀ (ι : Type) (B : ControlledPacketTests F b (Z.familyAdmission reserve pos) ι),
        B.InAngularRooms → ChartCarries V.chart V.power B →
        let A := B.weaken (Z.refines_familyAdmission pos) rfl
        ∀ seed : ∀ i, PacketFlagEvaluation (Y e).core (A.test i), ScalarReplyWithCutoffs A cuts seed (g e) 0 0 := by
  intro Z
  obtain ⟨cuts, reply⟩ := gapCutoffsOnSide (D := D) shape e x active O inside low w
  refine ⟨cuts, ?_⟩
  intro I B angular held
  have fit : (Z.familyAdmission (D.reserve x) (D.reserve_nonnegative x)).Refines (Z.familyAdmission reserve pos) :=
    ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
      fun _ h => h, Subset.rfl, le_rfl, le_rfl, add_le_add_right enough _, Subset.rfl, Subset.rfl, fun _ h => h⟩
  have rooms : (B.weaken fit rfl).InAngularRooms :=
    ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular
  have carried : ChartCarries V.chart V.power (B.weaken fit rfl) := held.weaken fit (fun _ => rfl)
  have read := reply I (B.weaken fit rfl) rooms carried
  dsimp only at read
  rw [family_weaken_trans B (Z.refines_familyAdmission (D.reserve_nonnegative x)) fit rfl rfl] at read
  exact read

#print axioms gapCutoffsWithReserve

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
