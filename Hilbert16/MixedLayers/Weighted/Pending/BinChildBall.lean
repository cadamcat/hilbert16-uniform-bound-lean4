import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
/-! # A quantitative domain for a same-stage child extraction -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The child extraction stays in its domain on a quantitative transition ball. The bin and
centre vary after the constants. The child retains the parent's stage.
Source: `08-mixed.tex:646–675,1152–1183,1299–1303`. -/
def MixedWeightedChart.BinChildBall (X : MixedWeightedChart word A) : Prop :=
  ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m), X.lead.val < j → j < X.binLimit →
    ∃ (Np : ℕ) (ρ C₀ ε₀ e₀ : ℝ), 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 < e₀ ∧
      ∀ (p : ℤ),
        ∀ (x₀ : ComplexSpace (n + k)) (W delta : ℝ), 1 ≤ W → 0 < delta → delta ≤ 1 →
          x₀ ∈ (X.pres ν hν (bandStage X.binNode j) p).extractDomain j →
          complexOrdinaryPart x₀ ∈ X.boxRoom →
          (∀ l : Fin m, j ≤ l.val → ‖flagScales X.baseExtension x₀ l‖ ≤ W) →
          (j ≤ X.binNode.val → (X.poleRatio ν hν).Regular ((X.basePres ν hν).pointAt j x₀) ∧
            poleRatioSector (X.poleInverseRadius ν hν)
              ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j x₀)) ∧
            (X.poleLattices ν hν j).Separated
              ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j x₀)) delta ∧
            ‖(X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j x₀)‖ ≤ W ∧
            ∃ delta' : ℝ, 0 < delta' ∧
              (X.poleLattices ν hν j).Separated
                ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j x₀)) delta' ∧
              X.detuning ν hν j x₀ ≤ e₀ * delta') →
          (∀ t, ¬ (X.basePres ν hν).Early j t → ‖(X.basePres ν hν).argument t x₀‖ ≤ e₀) →
          (∀ t, (X.basePres ν hν).Current j t →
            ‖(X.basePres ν hν).argument t x₀‖ ≤ ρ * (delta / W) ^ Np / 4) →
          (∀ t, ‖(X.basePres ν hν).shifted (j + 1) t x₀‖ ≤ W) →
          ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m Np C₀ ε₀ 0 W 0 delta),
          binModulus X.baseExtension X.binNode x ∈ binRange p →
          x ∈ (X.pres ν hν (bandStage X.binNode j) p).extractDomain (j + 1)

end Hilbert16.MixedLayers
