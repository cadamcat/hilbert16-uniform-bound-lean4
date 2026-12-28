import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.RequestRooms.AngularRooms
/-!
# Chart rooms are rooms of the request

A test in the rooms of a flag chart, at given join angles and a given side weight, is in the
angular rooms of its request at those parameters: the chart rooms are the request's buffered
rooms, with the chart backgrounds carried by the test's determinations.
Source: `04-calculus.tex:46–52,128–133`; `02-flags.tex:581–634`.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}

/-- A test in the rooms of a flag chart, at the join angles `p.epsilon` and the side weight
`p.side`, is in the angular rooms of its request at `p`.
Source: `04-calculus.tex:46–52,128–133`; `02-flags.tex:581–634`. -/
theorem PacketTest.InAngularRoomsAt.of_chartTestRooms {C : RealFlagCoordinates F n b}
    {E : FlagChartExtension C} {T : PacketTest F n b R} {p : AngularParameters m}
    (h : ChartTestRooms E T)
    (epsilon : ∀ j, T.geometry.epsilon j = p.epsilon j)
    (sideWeight : T.geometry.sideWeight = p.side) :
    T.InAngularRoomsAt p :=
  ⟨epsilon, sideWeight, h.2⟩

/-- A test in the rooms of a flag chart, at its request's side weight, is in the angular rooms of
its request.
Source: `04-calculus.tex:46–52,128–133`; `02-flags.tex:581–634`. -/
theorem PacketTest.InAngularRooms.of_chartTestRooms {C : RealFlagCoordinates F n b}
    {E : FlagChartExtension C} {T : PacketTest F n b R} (h : ChartTestRooms E T)
    (sideWeight : T.geometry.sideWeight = R.minimumSideWeight) :
    T.InAngularRooms :=
  ⟨T.geometry.epsilon, PacketTest.InAngularRoomsAt.of_chartTestRooms h (fun _ => rfl) sideWeight⟩

/-- A family in the rooms of a flag chart, at one common set of join angles and one common side
weight at least the request's, is in the angular rooms of its request.
Source: `04-calculus.tex:46–52,128–133`; `02-flags.tex:597`; `03-separation.tex:191–204,1358`. -/
theorem ControlledPacketTests.InAngularRooms.of_chartTestRooms {C : RealFlagCoordinates F n b}
    {E : FlagChartExtension C} {ι : Type} {A : ControlledPacketTests F b R ι}
    (h : ∀ i, ChartTestRooms E (A.test i)) (p : AngularParameters m)
    (side_le : R.minimumSideWeight ≤ p.side)
    (epsilon : ∀ i j, (A.test i).geometry.epsilon j = p.epsilon j)
    (sideWeight : ∀ i, (A.test i).geometry.sideWeight = p.side) :
    A.InAngularRooms :=
  ⟨p, side_le, fun i =>
    PacketTest.InAngularRoomsAt.of_chartTestRooms (h i) (epsilon i) (sideWeight i)⟩

end Hilbert16.Blueprint
