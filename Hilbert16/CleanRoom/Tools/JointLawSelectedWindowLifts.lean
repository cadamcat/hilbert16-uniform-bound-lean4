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
import Hilbert16.CleanRoom.Tools.JointLawLocalWindowLift
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
/-! # The lift of each selected first frame service -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Set Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C}
  {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

/-- The selected frame-class service pays the local bounded lifts at
the datum's first answers, using each answer's own ordinary room.
Source: `03-separation.tex:91–112,142–172,1211–1299`;
`04-calculus.tex:46–77,223–241,494–537,695–817`. -/
theorem windowLifts_first (P : OwnAnswers V growth) (S : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : P.FirstRoomsIn S)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ S.ceiling T j) →
      WindowServesRoomsWith V.chart V.mark V.order V.power near S.depth (S.jets T) Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) (orders : ∀ R, 10 ≤ (P.plan R).working.taylorOrder) :
    ∀ R, WindowTrackedLiftThrough P (P.answers.working (P.first R)).ordinary.larger (P.first R) := by
  intro R
  let a := P.first R
  let W := P.answers.working a
  obtain ⟨bound, jet, taylor, below⟩ := within.2 a
  obtain ⟨lead, lead0, atClass⟩ := window bound W jet taylor below
  obtain ⟨side, served⟩ := atClass W (PacketRequest.SameBeforeCeiling.refl W) (fun _ => le_rfl)
  exact windowTrackedLiftThrough_of_localFrameService P a regime served lead0 backgrounds (within.1 R)
    S.neighbourhood (orders R)

/-- The selected frame-class service pays the bounded lift on the
chosen answer's own ordinary room, with its exact contours.
Source: `03-separation.tex:91–112,142–172,1211–1299`; `04-calculus.tex:46–77,695–817`. -/
theorem windowLifts_first_withGeometry (P : OwnAnswers V growth) (S : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : P.FirstRoomsIn S)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ S.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) (orders : ∀ R, 10 ≤ (P.plan R).working.taylorOrder) :
    ∀ R, WindowTrackedLiftThroughWithGeometry P (P.answers.working (P.first R)).ordinary.larger (P.first R) := by
  intro R
  let a := P.first R
  let W := P.answers.working a
  obtain ⟨bound, jet, taylor, below⟩ := within.2 a
  obtain ⟨_, _, lead, lead0, atClass⟩ := window bound W jet taylor below
  obtain ⟨_, served⟩ := atClass W (PacketRequest.SameBeforeCeiling.refl W) (fun _ => le_rfl)
  exact windowTrackedLiftThrough_of_localFrameService_withGeometry P a regime served lead0 backgrounds (within.1 R)
    S.neighbourhood (orders R)

#print axioms windowLifts_first_withGeometry

#print axioms windowLifts_first

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
