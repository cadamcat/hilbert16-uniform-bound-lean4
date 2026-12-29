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
# `ratio_add_perturbation_zero`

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

theorem ratio_add_perturbation_zero {a b da db : ℕ → ℝ}
    (hb : Tendsto b atTop atTop)
    (h : Tendsto (fun q => a q / b q) atTop (𝓝 0))
    (hda : Tendsto da atTop (𝓝 0)) (hdb : Tendsto db atTop (𝓝 0)) :
    Tendsto (fun q => (a q + da q) / (b q + db q)) atTop (𝓝 0) := by
  have hdb_lo : ∀ᶠ q in atTop, (-1 : ℝ) ≤ db q :=
    (hdb.eventually (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num))).mono fun q hq => le_of_lt hq
  have hdb_hi : ∀ᶠ q in atTop, db q ≤ (1 : ℝ) :=
    (hdb.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))).mono fun q hq => le_of_lt hq
  have hda_lo : ∀ᶠ q in atTop, (-1 : ℝ) ≤ da q :=
    (hda.eventually (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num))).mono fun q hq => le_of_lt hq
  have hda_hi : ∀ᶠ q in atTop, da q ≤ (1 : ℝ) :=
    (hda.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))).mono fun q hq => le_of_lt hq
  have hb_big : ∀ᶠ q in atTop, (2 : ℝ) < b q := hb.eventually (eventually_gt_atTop 2)
  have hdbb : Tendsto (fun q => db q / b q) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero hdb_lo hdb_hi hb
  have f3 : Tendsto (fun q => (1 : ℝ) + db q / b q) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hdbb
  have f4 : Tendsto (fun q => ((1 : ℝ) + db q / b q)⁻¹) atTop (𝓝 (1⁻¹)) :=
    (continuousAt_inv₀ one_ne_zero).tendsto.comp f3
  have hbq : ∀ᶠ q in atTop, b q ≠ 0 := hb_big.mono fun q hq => ne_of_gt (by linarith)
  have hdbq : ∀ᶠ q in atTop, b q + db q ≠ 0 := by
    filter_upwards [hb_big, hdb_lo] with q h1 h2; linarith
  have heq : (fun q => a q / (b q + db q)) =ᶠ[atTop]
      (fun q => (a q / b q) * ((1 : ℝ) + db q / b q)⁻¹) := by
    filter_upwards [hbq, hdbq] with q h1 h2; field_simp
  have fa : Tendsto (fun q => a q / (b q + db q)) atTop (𝓝 0) := by
    rw [tendsto_congr' heq]; simpa using h.mul f4
  have hdenom : Tendsto (fun q => b q + db q) atTop atTop := by
    have hb2 : Tendsto (fun q => b q / 2) atTop atTop :=
      Tendsto.atTop_div_const (show (0 : ℝ) < 2 by norm_num) hb
    have hle : ∀ᶠ q in atTop, b q / 2 ≤ b q + db q := by
      filter_upwards [hb_big, hdb_lo] with q h1 h2; linarith
    exact tendsto_atTop_mono' atTop hle hb2
  have fb : Tendsto (fun q => da q / (b q + db q)) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero hda_lo hda_hi hdenom
  have efin : (fun q => (a q + da q) / (b q + db q)) =
      fun q => (a q / (b q + db q)) + (da q / (b q + db q)) := by
    funext q; rw [add_div]
  rw [efin]; simpa using fa.add fb
