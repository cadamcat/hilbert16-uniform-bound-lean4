import Hilbert16.AdditiveA.ChargeData
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.MixedLayers.Convolution
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Regime
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ChargeReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedAdditiveFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedLayerPlanUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedOneRateFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.IdentifiedReplay
/-! # Every concrete dispersal is replayed

The construction of the original dispersal is repeated for the projected
primitive on the refined chart, with the same library and size bound.
Source: `04-calculus.tex:95–122,1107–1144`, `07-regular.tex:433–641`,
`08-mixed.tex:1366–1534`, `11-counting.tex:838–894`. -/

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

end Hilbert16.CleanRoom.Refinement
