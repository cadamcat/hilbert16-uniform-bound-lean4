import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedLibrarySize
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastAdmissibilityDefs
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastCoefficientMajorant
import Hilbert16.MixedLayers.FastCoefficientNormal
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Rooms
/-! # Ordinary analyticity of the full-chart coefficients -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

/-- Each fixed full-chart coefficient is analytic on the smaller bounded-argument box.
Source: `08-mixed.tex:1094–1118,1130–1135,1377–1400`.

First bound the inverse-slope coefficient in the finite formal norm at budget q, using nested
layer disks and the compensated input state derivative. Balanced projection, the primitive,
unit operations and the finite fiber recursion preserve the estimate. Group the endpoint
fast indices at fixed decay charge using that bound on a larger box, then use locally normal
convergence on the displayed factor-two box. No analyticity of the full h-series is claimed. -/
theorem fastTerminalCoefficient_regular (h : S.damped = true) (G : MixedTreeCoefficients S)
    (Phi : MixedFastChartLibrary S) (degree : ℕ) (tau : ℚ) (ell q : ℕ) :
    AnalyticOnNhd ℂ (fastTerminalCoefficient S degree tau ell q)
      (mixedCoefficientBox S (2 * (mixedDampedSize G Phi).amplitude)
        (2 * (mixedDampedSize G Phi).inputRadius) (2 * (mixedDampedSize G Phi).parameterRadius)) := by
  obtain ⟨D⟩ := nonempty_fastEndpointCoefficientData h G Phi degree ell q
  exact fastTerminalCoefficient_regular_from_data D tau

end Hilbert16.MixedLayers
