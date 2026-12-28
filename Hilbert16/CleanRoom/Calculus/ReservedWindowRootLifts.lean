import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftAtAnswer
/-! # Receding point lifts at the first stored answers -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}

/-- The order bound of the first stored answer selects a bounded
point lift whose finite trials pay the requested leads on a tail.
Source: `03-separation.tex:91–112,142–172,1211–1299,1335–1392`;
`04-calculus.tex:46–77,695–817`. -/
theorem windowLiftsAlong_first_withGeometry (P : OwnAnswers V growth) (S : RoomService V near)
    (regime : PacketRegimeWitness C) (within : P.FirstRoomsIn S)
    (window : ∀ bound : ℕ,
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ S.ceiling bound j) →
        ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) (orders : ∀ R, 10 ≤ (P.plan R).working.taylorOrder) :
    ∀ R, WindowTrackedLiftAlongWithGeometry P near (P.first R) := by
  intro R
  let a := P.first R
  let W := P.answers.working a
  obtain ⟨bound, jet, taylor, below⟩ := within.2 a
  obtain ⟨_, _, lead, lead0, atClass⟩ := window bound W jet taylor below
  obtain ⟨_, served⟩ := atClass W (PacketRequest.SameBeforeCeiling.refl W) (fun _ => le_rfl)
  exact windowTrackedLiftAlong_of_frameService_withGeometry P a regime served lead0 backgrounds (within.1 R)
    S.neighbourhood (orders R)

#print axioms windowLiftsAlong_first_withGeometry

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
