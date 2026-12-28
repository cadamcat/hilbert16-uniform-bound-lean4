import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerLeafBridge
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Terminal coefficients of the stable extraction

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.

At the last band every small argument of the stable presentation is extracted:
the terminal function of an exponent tuple is the finite sum over inverse-clock
degrees and matching multi-indices of small Taylor coefficients of the stable
value at zero small arguments, times products of the ordinary factors. Its germ
is the coefficient of the formal triple series in the arrays `exp (-q)`,
`q exp (-q)` and `q⁻¹`: both are the flag expansion of the same analytic
function of the small arguments, and coincident exponent tuples are added with
their factors in both.

Source: `07-regular.tex:478–509`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- The terminal function of the stable presentation at an exponent tuple, at a
complex ordinary point: the terminal extractions of every inverse-clock degree
of its charge, summed (finitely many are nonzero). -/
def stableLeafValue (X : StableChargeDescription Φ) (C : StableCertificate K S) (word : List (Fin a))
    (A : PrimitiveFlagMap (.stable S C) D) (ν : Space m) (w : ComplexSpace n) : ℂ :=
  ∑ᶠ d : ℕ, (stablePresentation X C word (stableChartData A) (stableCharge A ν) d).extract m le_rfl ν
    (Fin.append w 0)

end Hilbert16.OneRateLayers
