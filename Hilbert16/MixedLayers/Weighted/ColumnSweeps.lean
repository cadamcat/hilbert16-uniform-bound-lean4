import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SweepColumnDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Real lattice sweep bounds of a weighted chart -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- The real lattice sweeps of a weighted chart along the real columns controlled by its extension and box.
Source: `08-mixed.tex:611–631,1285–1297,1510–1528`; `02-flags.tex:879–899`; `04-calculus.tex:101–127`. -/
def MixedWeightedChart.ColumnSweeps {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} {word : List (Fin a)}
    {A : PrimitiveFlagMap (.mixed S C) D} (X : MixedWeightedChart word A) : Prop :=
  ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m), X.lead < j → j ≤ X.binNode →
    ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus), ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ Xv V : ℝ,
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ (O : Set ℝ) (T : SweepColumn F n),
          SweepColumnControlled (X.baseExtension.restrict X.radius X.radius_pos) X.boxRoom M pw εm O T →
          2 ≤ T.geometry.jetOrder →
          ∀ (i : Fin (X.poleLattices ν hν j.val).count) (a L : ℝ), Icc a (a + L) ⊆ O →
            (∀ u ∈ Icc a (a + L), H.Ready T.path u) →
            ∃ x : ℝ → ℝ, Differentiable ℝ x ∧ Differentiable ℝ (deriv x) ∧
              ∀ u ∈ Icc a (a + L),
                x u = (X.poleLattices ν hν j.val).multiple i *
                    ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val (T.input u))).re ∧
                  Xv ≤ x u ∧ V ≤ deriv x u ∧ |deriv (deriv x) u / deriv x u ^ 2| ≤ Cs / x u

end Hilbert16.MixedLayers
