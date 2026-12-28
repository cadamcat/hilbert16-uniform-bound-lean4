import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Terminal extraction values of weighted charts -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The terminal extraction of a weighted chart uses the charge and final bin of its exponent.
Source: `08-mixed.tex:1138–1183,1366–1408`. -/
def MixedWeightedChart.leafValue (X : MixedWeightedChart word A) (e : Space m)
    (w : ComplexSpace n) : ℂ :=
  if hν : 0 ≤ X.charge e then
    (X.pres _ hν true (X.finalBin e)).extract m le_rfl e (Fin.append w (0 : ComplexSpace k))
  else 0

end Hilbert16.MixedLayers
