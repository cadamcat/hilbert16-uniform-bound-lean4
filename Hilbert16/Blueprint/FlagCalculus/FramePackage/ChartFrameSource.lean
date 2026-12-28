import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems

/-!
# `chartFrameSource`

One declaration of `Hilbert16.Blueprint.FlagCalculus.FramePackage`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A packet in the chart frame of `E` as a base packet: its seed condition is a chart-frame
background evaluation on a test with the chart rooms of `E`.
Source: 04-calculus.tex:90–158. -/
def chartFrameSource {Cr : RealFlagCoordinates F n b} (E : OneRateLayers.FlagChartExtension Cr)
    (hE : FlagChartRegular E) {C : PacketCore (OneRateLayers.FlagLift F) F n b}
    (Y : FrameAtom C) : SeededFrameAtom C where
  toFrameAtom := Y
  Good := fun _ T Ev => ChartFrameBackgroundEvaluation E hE Ev ∧ OneRateLayers.ChartTestRooms E T
