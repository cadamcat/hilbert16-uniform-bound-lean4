import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.PacketCalculus.CanonicalRoom
/-!
# A fixed inner ordinary room of a weighted charge chart

The canonical room is chosen from the chart box before any finite request.
Its smaller room has compact closure and one positive slack into the chart box.
Source: `08-mixed.tex:1239–1246`; `04-calculus.tex:46–77`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The fixed ordinary room inside the weighted chart's analytic box. -/
def MixedWeightedChart.innerOrdinaryRoom (X : MixedWeightedChart word A) : OrdinaryRoom n b :=
  PacketCalculus.canonicalRoom X.boxRoom X.boxRoom_open X.germ_mem_boxRoom

/-- The compactly contained inner box for the weighted chart's plans. -/
def MixedWeightedChart.innerBox (X : MixedWeightedChart word A) : Set (ComplexSpace n) :=
  X.innerOrdinaryRoom.smaller

end Hilbert16.MixedLayers
