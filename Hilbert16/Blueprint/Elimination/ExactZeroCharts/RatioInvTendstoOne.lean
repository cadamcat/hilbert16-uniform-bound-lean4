import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
import Hilbert16.RetestCompatibility.Ordinary.MonomialProductConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.Blueprint.FlagCalculus.CertifiedBackgroundTransport
import Hilbert16.Blueprint.RealLiftFiniteBoundsCopies
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphSources
import Hilbert16.TerminalAtlas.InitialChartCore

/-!
# `ratio_inv_tendsto_one`

One declaration of `Hilbert16.Blueprint.Elimination.ExactZeroCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

theorem ratio_inv_tendsto_one {a b : ℕ → ℝ} (_ha : ∀ q, 0 < a q) (_hb : ∀ q, 0 < b q)
    (h : Tendsto (fun q => a q / b q) atTop (𝓝 1)) :
    Tendsto (fun q => b q / a q) atTop (𝓝 1) := by
  have e : (fun q => b q / a q) = fun q => (a q / b q)⁻¹ := by
    funext q; rw [inv_div]
  rw [e, show (1 : ℝ) = 1⁻¹ by simp]
  exact (continuousAt_inv₀ one_ne_zero).tendsto.comp h
