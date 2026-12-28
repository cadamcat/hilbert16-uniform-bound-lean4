import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.NormAndBgBounds
/-! # Normalization jets for the fixed source family -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The existing spatial normalization estimate applies before a numerical loss level is chosen. -/
theorem normalization_logJetBound (X : MixedWeightedChart word A)
    (r : NormalizationRequest m) (Nw : ℕ) :
    ∃ Kn : ℝ, 0 ≤ Kn ∧ ∀ (s : ℝ), 0 ≤ s → ∀ x₀ : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) X.radius →
      (∀ l, r.band ≤ l → |(flagScales X.extension x₀ l).re| +
        logPlusNorm (flagScales X.extension x₀ l) ≤ s) →
      ∀ wd : List (ComplexDerivativeSlot (n + k)), wd.length ≤ Nw →
        logPlusNorm (complexIndependentJet wd
          (fun x => Complex.exp (∑ l, (r.exponent l : ℂ) *
            flagScales X.extension x l)) x₀) ≤ Kn * s + Kn := by
  exact X.normalization_logJetBound r Nw

end Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory
