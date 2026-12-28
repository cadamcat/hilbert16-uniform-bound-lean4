import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.PacketCalculus.CanonicalRoom
/-!
# A fixed inner ordinary room of a charge chart

The canonical room of the chart's box is chosen before any finite request.
Its smaller room has compact closure, and its positive slack keeps a ball
about every point of that closure inside the original box.
Source: `08-mixed.tex:1239–1246`; `04-calculus.tex:46–77`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

/-- The fixed ordinary room inside the charge chart's analytic box. -/
def MixedChargeChart.innerOrdinaryRoom (X : MixedChargeChart G c₀ word A) : OrdinaryRoom n b :=
  PacketCalculus.canonicalRoom X.boxRoom X.boxRoom_open X.germ_mem_boxRoom

/-- The compactly contained inner box used by the charge chart's plans. -/
def MixedChargeChart.innerBox (X : MixedChargeChart G c₀ word A) : Set (ComplexSpace n) :=
  X.innerOrdinaryRoom.smaller

end Hilbert16.MixedLayers
