import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.RequestRooms.AngularRooms
/-! # Rate and gap comparisons on the given reference class

The first vertical comparison supplies ordinary room growth with an
empty extra threshold. Keeping only the original rates and gaps then
leaves every quantitative control of the admitted family unchanged.
Source: `02-flags.tex:338–364`; `03-separation.tex:91–112,142–172`;
`04-calculus.tex:34–77,223–241,291–313,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamilyPreparation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

theorem ScheduledFamilyBounds.Contains.rates {K : ScheduledFamilyBounds m} (within : K.Contains A)
    (regular : OrdinaryRoomGrowth A.test ⟨[]⟩) :
    K.Contains (rateGapInput A ⟨[]⟩ CommonFar.nil regular) := by
  classical
  obtain ⟨reserve, ⟨angles, side, hard⟩, taylor⟩ := within
  refine ⟨reserve, ⟨angles, side, ⟨hard.common, hard.polylog, hard.buffer, hard.start, hard.anchor,
    hard.side, hard.rooms, ?_, hard.error, hard.smallJets, hard.cap, hard.drift, hard.taylor⟩⟩, taylor⟩
  intro e
  rw [hard.rates e]
  change _ ↔ e ∈ A.threshold.comparisons.filter (fun d => decide (RateGapExpression d.1)) ∧ _
  simp only [List.mem_filter, decide_eq_true_eq, and_assoc, and_self]

#print axioms ScheduledFamilyBounds.Contains.rates

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
