import Hilbert16.CleanRoom.Calculus.CertifiedFrameDatum
import Hilbert16.CleanRoom.Tools.JointLawTrackedLift
/-! # Tracked lifts at the chosen answers

At the answer chosen for a request, whose working request keeps its larger room inside the neighbourhood of the service,
lies below the ceilings of the service and has Taylor order at least ten, the served lift through the points of members
is a tracked lift through them: a family within its controls is in the angular rooms, slow on its forward range at the
modulus of the controls, explicit from its working starts, with the consecutive floor after its common starts and buffer
powers at most eight.
Source: `02-flags.tex:288–407,581–697`; `03-separation.tex:78–112,1211–1299,1335–1392`; `04-calculus.tex:34–77,695–817`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}

/-- The served lifts through the points of members at the chosen answers.
Source: `02-flags.tex:288–407,581–697`; `03-separation.tex:78–112,1211–1299,1335–1392`; `04-calculus.tex:34–77,695–817`. -/
theorem trackedLiftThrough_first (P : OwnAnswers V growth) (S : RoomService V near) (anchors : PacketRegimeWitness C₀)
    (within : P.FirstRoomsIn S) (orders : ∀ R, 10 ≤ (P.answers.working (P.first R)).taylorOrder)
    (R : PacketRequest m n k b) : TrackedLiftThrough P near (P.first R) := by
  obtain ⟨jets, side, θ, Dfix, θ0, lift⟩ := exists_trackedLift S (depth := S.depth) (ceiling := S.ceiling)
    (fun W ⟨T, jet, taylor, below⟩ => S.servesRooms T W jet taylor below) anchors P.answers (P.first R)
    (within.1 R) (within.2 _) (orders R)
  refine ⟨jets, side, θ, Dfix, θ0, fun W jetW taylorW sideW epsW boxes ι A lift' controls inControls carried marks => ?_⟩
  exact lift W jetW taylorW sideW epsW boxes ι A lift' inControls.inAngularRooms ⟨controls.slow, inControls.slow⟩
    inControls.explicit inControls.floor inControls.buffers carried marks

end Hilbert16.CleanRoom.JointGrowth
