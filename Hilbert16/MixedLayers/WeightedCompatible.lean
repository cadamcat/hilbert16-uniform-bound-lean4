import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TerminalRecipe
/-! # The input room of a weighted mixed chart

A weighted chart belongs to the mixed library in whose input room its
certificate lies. The same size bound gives the chart of the same primitive on
a refined flag, as for one layer and for a stable block.
Source: `08-mixed.tex:519–815,1366–1491`, `04-calculus.tex:1107–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The certificate lies in the damped input room when the second clock leads,
and in the tree input room when the first clock leads.
Source: `08-mixed.tex:519–815,1426–1491`. -/
inductive MixedWeightedCompatible (A : PrimitiveFlagMap (.mixed S C) D) : Prop
  | fast (damped : S.damped = true) (G : MixedTreeCoefficients S) (Φ : MixedFastChartLibrary S)
      (compatible : (mixedDampedSize G Φ).Compatible C) (order : (mixedRegime A).order = .gt)
  | small (G : MixedTreeCoefficients S) (compatible : (mixedTreeSize G).Compatible C)
      (order : (mixedRegime A).order = .lt)

end Hilbert16.MixedLayers
