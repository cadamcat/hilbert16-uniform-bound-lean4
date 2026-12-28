import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.ChartRooms
/-!
# Chart rooms of an evaluated test

A test in the angular rooms of its request that is evaluated on the core of a flag chart is in
the chart rooms: its rooms have the buffered shape of the request, and on each room the evaluation
reads the packet's own backgrounds, which are the chart backgrounds at the test's ordinary values.
Source: `04-calculus.tex:46–52,93–99,128–133`; `03-separation.tex:78–86`; `02-flags.tex:581–634`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

namespace FlagRawJet

variable {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- A test in the angular rooms of its request, evaluated on the core of a flag chart, is in the
chart rooms: the evaluation identifies the test's band backgrounds on each room with the packet's
backgrounds, which are the chart backgrounds at the ordinary values.
Source: `04-calculus.tex:46–52,93–99,128–133`; `03-separation.tex:78–86`. -/
theorem chartTestRooms_of_evaluation (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {p : AngularParameters m}
    (hT : T.InAngularRoomsAt p)
    (Ev : PacketFlagEvaluation (J.toCore hm) T) : ChartTestRooms E T := by
  refine ⟨fun sign j z hz l => ?_, hT.2.2⟩
  rw [← Ev.background_identity sign j l z hz]
  obtain ⟨W, r, -, hzW, -, hrep⟩ := (Ev.background sign j l).locally_represented z hz
  obtain ⟨-, hjet⟩ := hrep z ⟨hzW, hz⟩
  rw [hjet []]
  dsimp only [complexIndependentJet]
  refine (flagBackgroundRaw_zero (E := E) l j.castSucc r (T.input z)).trans ?_
  exact congrArg (fun w => E.background w l) (funext fun i =>
    Fin.append_left (T.ordinary.value z) (fun j => Complex.exp (T.path.freeLog z j)) i)

end FlagRawJet

end Hilbert16.OneRateLayers
