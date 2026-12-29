import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PreparedBoundedInside
import Hilbert16.CleanRoom.Calculus.PreparedWindowTerminal
/-! # The angular inside estimates at a selected bounded answer -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.windowTrackedHistories service regime within)

/-- The selected native bounded samples, taken at the actual first
response of each prepared finite request, give the angular bound,
ordinary limits and free-derivative decay.
Source: `03-separation.tex:91–112,142–172,1211–1299,1335–1427`;
`04-calculus.tex:494–605,695–817`. -/
theorem insideCoreMark_of_windowHistoriesWith {minimum : Option ℝ} (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (lifts : ∀ R, WindowTrackedLiftThrough P (P.answers.working (P.first R)).ordinary.larger (P.first R))
    (hm : 0 < m)
    (continuation : RoomComplexPathSupply C ((H).datum regime later targets probes order coherence))
    (symbols : let D := (H).datum regime later targets probes order coherence
      ∀ positive, GrowthFixedByWords D continuation (retainedChain hm C D positive)) :
    InsideCoreMarkWith .bounded minimum ((H).datum regime later targets probes order coherence) continuation V.mark := by
  refine insideCoreMark_of_preparedBoundedWith (minimum := minimum) hm symbols fun positive L leaves finite length zero => ?_
  refine preparedBoundedJoint_of_lift ?_ hm positive L leaves finite length zero
  intro R joinless
  let O := (P.answers.working (P.first R)).ordinary
  let T := P.windowTerminalSuccessors (within := within) later targets probes order coherence O (within.1 R)
    window backgrounds
  exact ⟨T, P.first R, (P.paid R).1, (P.joins R).trans joinless,
    preparedBoundedPointLift_of_windowLift later targets probes order coherence O (within.1 R)
      window backgrounds (P.first R) (lifts R)⟩

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
