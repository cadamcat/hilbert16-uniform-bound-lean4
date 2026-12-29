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
# `logDiff_of_ratio_one'`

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

theorem logDiff_of_ratio_one' {s t : ℕ → ℝ} (hs : ∀ q, 0 < s q)
    (ht : ∀ q, 0 < t q)
    (h : Tendsto (fun q => t q / s q) atTop (𝓝 1)) :
    Tendsto (fun q => Real.log (t q) - Real.log (s q)) atTop (𝓝 0) := by
  have e : (fun q => Real.log (t q) - Real.log (s q)) =
      fun q => Real.log (t q / s q) := by
    funext q; rw [Real.log_div (ne_of_gt (ht q)) (ne_of_gt (hs q))]
  rw [e, show (0 : ℝ) = Real.log 1 by simp]
  exact (Real.continuousAt_log one_ne_zero).tendsto.comp h
