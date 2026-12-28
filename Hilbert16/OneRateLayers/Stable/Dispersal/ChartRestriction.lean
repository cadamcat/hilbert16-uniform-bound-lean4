import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ComplexifyBall
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
/-!
# Restricting a flag chart extension to a small ordinary ball

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.

The holomorphic chart data of a flag substitution can be restricted to a
complex ordinary ball around the germ point, with the real ordinary ball
shrunk accordingly. On a ball whose doubled ball lies in the original domains
all holomorphic data and their derivatives are bounded, uniformly for every
test that uses them.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

variable {S : StableSpec} {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S}

/-- The restriction of stable chart data to a restricted chart. -/
def StableChartData.restrict {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (Y : StableChartData A E) (ρ : ℝ) (hρ : 0 < ρ) : StableChartData A (E.restrict ρ hρ) where
  clock := Y.clock.restrict ρ hρ
  bounded := fun j => (Y.bounded j).restrict ρ hρ

theorem StableChartData.restrict_ordinaryDomain {A : PrimitiveFlagMap (.stable S C) D}
    {E : FlagChartExtension D} (Y : StableChartData A E) (ρ : ℝ) (hρ : 0 < ρ) :
    (Y.restrict ρ hρ).ordinaryDomain ⊆ Y.ordinaryDomain ∩ Metric.ball (complexify b) ρ :=
  fun _ hw => ⟨⟨⟨hw.1.1.1, hw.1.2⟩, hw.2⟩, hw.1.1.2⟩

end Hilbert16.OneRateLayers
