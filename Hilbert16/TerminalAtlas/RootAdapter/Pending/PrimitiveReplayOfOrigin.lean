import Hilbert16.AdditiveA.ChargeData
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.Convolution
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Regime
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.WeightedCompatible
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ChargeReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.IdentifiedReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.OneRateReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.WeightedReplay
/-! # Every concrete dispersal is replayed

The construction of the original dispersal is repeated for the projected
primitive on the refined chart, with the same library and size bound.
Source: `04-calculus.tex:95–122,1107–1144`, `07-regular.tex:433–641`,
`08-mixed.tex:1366–1534`, `11-counting.tex:838–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.MixedLayers Hilbert16.RawPackets

variable {a m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- The clocks of a charge chart have one leading node.
Source: `08-mixed.tex:209–234`. -/
theorem _root_.Hilbert16.MixedLayers.MixedChargeChart.order_eq {K : ScalarKernel a} {spec : MixedSpec}
    {cert : MixedCertificate K spec} {G : MixedTreeCoefficients spec} {c₀ : ℝ} {word : List (Fin a)}
    {A : PrimitiveFlagMap (.mixed spec cert) C} (X : MixedChargeChart G c₀ word A) :
    (mixedRegime A).order = .eq := by
  have same (e : Fin 2) : clockCoefficient (A.clockExpression e) = clockCoefficients (A.clockExpression e) := by
    cases A.clockExpression e <;> rfl
  have first : clockCoefficients (A.clockExpression 0) (mixedLeadNode A) ≠ 0 := by
    have read : clockCoefficients (A.clockExpression 0) = (mixedPrimary A).coefficient := by
      rw [(mixed_first_clock_primary A).choose_spec]
      rfl
    rw [read]
    exact (mixedLeadCoeff_pos A).ne'
  have second : clockCoefficients (A.clockExpression 1) (mixedLeadNode A) ≠ 0 := by
    rw [X.clock_ratio]
    exact mul_ne_zero X.ratio_pos.ne' first
  change compare (leadIndex (clockCoefficient (A.clockExpression 0)))
    (leadIndex (clockCoefficient (A.clockExpression 1))) = .eq
  rw [same,same,SeparatedFieldsLeaf.leadIndex_eq first (X.clock_lead 0),
    SeparatedFieldsLeaf.leadIndex_eq second (X.clock_lead 1)]
  exact compare_eq_iff_eq.mpr rfl

/-- The primitive of a concrete dispersal is replayed on every eligible
refined chart. Source: `04-calculus.tex:95–122,1107–1144`, `11-counting.tex:838–894`. -/
theorem primitiveReplay_of_origin {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b} {E : FlagChartExtension C}
    {X : ChartDispersal A word array E} (origin : ConcreteChartDispersalOrigin X) : PrimitiveReplay A word := by
  induction origin with
  | layer X cert compatible A word => exact layerReplay X cert compatible A word
  | stable X cert compatible A word => exact stableReplay X cert compatible A word
  | @weighted _ _ _ word A _ compatible _ =>
    cases compatible with
    | fast damped G Φ compatible order => exact fastReplay damped G Φ compatible A word order
    | small G compatible order => exact smallReplay G compatible A word order
  | @charge _ _ _ G _ word A X compatible =>
    exact chargeReplay G mixedClusterCalculus compatible A word X.order_eq
  | additive additive X A word => exact additiveReplay additive X A word
  | primitiveIdentification _ _ A1 word1 agreement replay => exact replay.identified A1 word1 agreement

#print axioms Hilbert16.MixedLayers.MixedChargeChart.order_eq
#print axioms primitiveReplay_of_origin

end Hilbert16.CleanRoom.Refinement
