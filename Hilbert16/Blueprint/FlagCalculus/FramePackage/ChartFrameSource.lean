import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom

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
