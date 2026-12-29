import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.PreparedWindowRays
/-! # The common history of a bounded ray service -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Set

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {W : PacketRequest m n k b}

/-- The selected class has a common lead for later rays at all the
smaller angles of the same request class. A carried strip chooses only
its far threshold.
Source: `03-separation.tex:91–112,142–147,191–205`; `04-calculus.tex:46–77,95–158,795–855`. -/
theorem windowRaySamples_of_class (service : RoomService V near) (regime : PacketRegimeWitness C₀)
    {depth : RayDepth V.chart} {jets : ℕ}
    (window : WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets W)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    ∃ history : ℝ, 0 ≤ history ∧ ∀ Q : PacketRequest m n k b, W.SameBeforeCeiling Q →
      (∀ j, Q.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
      ∀ {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι} {O : StripTests n b ι}
        {box : Set (ComplexSpace n)}, WindowTrackedPath V near A O box → R.backstep < Q.backstep →
        box ⊆ Q.ordinary.larger → WindowRaySamples V near Q history A O box := by
  obtain ⟨lead, lead0, atRequest⟩ := window
  let history := lead + 1 + 1
  have history0 : 0 ≤ history := by dsimp [history]; linarith
  refine ⟨history, history0, fun Q same cap {_R _ι _A _O _box} track shorter within => ?_⟩
  obtain ⟨_, rooms⟩ := atRequest Q same cap
  obtain ⟨far, common, ⟨rays⟩⟩ := windowRoomRays_of_explicitAt service.neighbourhood lead0 rooms.startsAt
    backgrounds V.room regime _ shorter track.explicit _ _ track.compact track.inside within track.range track.slow
  exact track.samples_of_rays history0 common rays

end Hilbert16.CleanRoom.JointGrowth
