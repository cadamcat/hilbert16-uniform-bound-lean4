import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.CleanRoom.Calculus.PlannedRequests
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
/-! # The one-rate primitives have the law of a list

The raws of a layer jet and of a stable jet are bounded on every column past a common threshold.
Source: `07-regular.tex:433–641`; `03-separation.tex:91–205`; `04-calculus.tex:34–77,90–134`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b}

/-- The chart dispersal of a layer jet. -/
abbrev layerDispersal {Φ : LayerComplexPassage B} (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :=
  layerChartDispersal X C hC A word (layer_chartColumnStructure X C hC A word)

end Hilbert16.CleanRoom.JointGrowth
