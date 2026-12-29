import Hilbert16.CleanRoom.Calculus.PreparedWindowTracking
import Hilbert16.CleanRoom.Calculus.ScheduledNativeRegistration
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessSelection
import Hilbert16.CleanRoom.Calculus.ScheduledSourceFrame
/-! # The fixed initial recording datum

On a common ordinary room the scalar family already registers
every answer below the frame ceiling. Reading on a smaller box or
at a greater admission distance does not change the stored states.
Source: `03-separation.tex:91–112,142–172,1335–1354`,
`04-calculus.tex:34–77,95–158,223–241,735–817`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates ReserveDraft
open private storeMember from Hilbert16.CleanRoom.Calculus.ScheduledSourceFrame

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {growth : PacketRequest m n k b → ℝ}
  {near : Set (ComplexSpace n)}

theorem joinlessSources (P : OwnAnswers V growth)
    (service : RoomService V near) (regime : PacketRegimeWitness C)
    (within : P.FirstRoomsIn service)
    (later : (P.windowTrackedHistories service regime within).LaterFamilies)
    (targets : (P.windowTrackedHistories service regime within).TargetFamilies)
    (probes : (P.windowTrackedHistories service regime within).ProbesAndAims)
    (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (B : ScheduledScalarData V.carrier C growth)
    (below : ∀ a : B.Answer, (∀ j, (B.working a).maximumJoinEpsilon j ≤ service.ceiling 0 j) →
      ∃ x, P.answers.working x = B.working a) :
    let D := (P.windowTrackedHistories service regime within).datum regime later targets probes order coherence
    B.JoinlessSources D := by
  intro D bound
  refine ⟨⟨near, service.neighbourhood.opened, service.neighbourhood.contains, service.ceiling 0,
    service.ceiling_positive 0⟩, fun area sub a _ _ _ _ small Q => ?_⟩
  obtain ⟨x, same⟩ := below a small
  have registration : ScheduledWindowRecording B area a (D.uniform_forward_anchors.certified (B.working a)) := by
    intro W
    choose history stored using storeMember P x same W.bounds (W.tracked.mono sub)
    exact ⟨history, stored, x, same, W.tracked.mono sub⟩
  obtain ⟨history, states, certified⟩ := registration Q
  exact ⟨B.working a, Q.select history states, id, tendsto_id, certified, fun _ _ => le_rfl, rfl,
    fun e he => ⟨e, he, rfl⟩, fun e he => ⟨e, he, rfl⟩, fun i =>
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, le_rfl, le_rfl, (Q.tracked.lifts i).symm,
        le_rfl, rfl, fun _ _ _ _ => rfl⟩⟩

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
