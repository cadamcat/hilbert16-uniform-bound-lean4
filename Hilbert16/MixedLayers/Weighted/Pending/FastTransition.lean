import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.Expansion
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionJets
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The leading fast-damping transition holds on balls about the far fringe points, with some expansion constant.
Source: `08-mixed.tex:677–690,918–1006`. -/
theorem fastCentral_transition (h : S.damped = true) (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (word : List (Fin a))
    (hbox : ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius),
      fastCoefficientPoint (fastChartData A) w ∈ mixedFastInnerBox S)
    (N ε : ℝ) (hε : 0 < ε) : ∃ K₁ : ℝ, FastTransitionBalls P g Φ κ word N ε K₁ := by
  obtain ⟨K₁, ρ, hρ, hT⟩ := fastCentral_transition_shifted h P g Φ κ hbox N ε hε
  exact fastTransitionBalls_of_shifted P g Φ κ word N ε K₁ ρ hρ hT

end Hilbert16.MixedLayers
