import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.NormalSeriesFiniteDim
import Hilbert16.MixedLayers.Pending.NormalSeriesPi
import Hilbert16.MixedLayers.Pending.SmallActualCoefficientSum
import Hilbert16.MixedLayers.Pending.SmallActualDiskAnalytic
import Hilbert16.MixedLayers.Pending.SmallActualMajorant
import Hilbert16.MixedLayers.Pending.SmallActualMassFiber
import Hilbert16.MixedLayers.Pending.SmallActualTermAnalytic
import Hilbert16.MixedLayers.Pending.SmallActualWeightBound
import Hilbert16.MixedLayers.SmallActualComponents
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalConvergence
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallResidueDefs
/-! # Actual normal sums and their original formal coefficients -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Sum the actual regularized residues normally, retaining their geometric mass bounds and formal array.
Source: `08-mixed.tex:691–705,724–768`. -/
theorem mixedSmallNormalActual {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (G : MixedTreeCoefficients S) (lamRoom : ℝ) (R : MixedSmallResidueCalculus)
    (P : MixedSmallDiskControl S) (Z : MixedSmallCoefficientBounds S)
    (N : MixedSmallNormalCoefficients G lamRoom) (V : MixedSmallChargeFunctions G lamRoom)
    (W : MixedSmallRegularComponents S)
    (hweight : ∀ (T : OrderedMixedTree S) x, x ∈ mixedSmallCoefficientRoom G lamRoom →
      ‖T.weight x‖ ≤ G.majorant T / (lamRoom * (1 + 4 / S.fastLower)) ^ T.eventCount) :
    MixedSmallNormalActual G lamRoom := by
  have hmajorant := mixedSmall_actualMajorant_moments G lamRoom N Z
  have hnorm := mixedSmall_actualTerm_bound G lamRoom N Z W hweight
  have hroom : IsOpen (mixedSmallActualRoom G lamRoom) :=
    (W.cone_open.preimage continuous_fst).inter (V.room_open.preimage continuous_snd)
  have hsum : ∀ ν : ℝ, 0 ≤ ν → ∀ l,
      AnalyticOnNhd ℂ (mixedSmallActualSum S ν l) (mixedSmallActualRoom G lamRoom) ∧
      ∀ w ∈ mixedSmallActualRoom G lamRoom,
        ‖mixedSmallActualSum S ν l w‖ ≤ ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i := by
    intro ν hν l
    have hh := normalSeries_finiteDimensional_analytic_bound
      (fun d U hU f v hv hv0 hf hb => normalSeries_pi_analytic_bound hU f v hv hv0 hf hb)
      hroom (mixedSmallActualTerm S ν l) (mixedSmallActualMajorant G ν)
      (hmajorant.2.1 ν) (hmajorant.1 ν) (mixedSmall_actualTerm_analytic G lamRoom N W ν hν l)
      (fun i w hw => hnorm.1 ν hν l i w hw)
    have hfun : (fun w => ∑' i : MixedSmallActualIndex S, mixedSmallActualTerm S ν l i w) =
        mixedSmallActualSum S ν l := by funext w; rfl
    exact ⟨hfun ▸ hh.1, hh.2⟩
  exact
    { majorant_nonnegative := hmajorant.1
      majorant_summable := hmajorant.2.1
      moments := hmajorant.2.2
      mass_fiber := mixedSmall_actualMajorant_mass_fiber G Z
      room_open := hroom
      analytic := fun ν hν l => (hsum ν hν l).1
      bounded := fun ν hν l => (hsum ν hν l).2
      term_cone := hnorm.1
      term_disk := fun ν hν l i y hy =>
        ⟨mixedSmall_actualTerm_disk_analytic P W ν l i y, hnorm.2 ν hν l i y hy⟩
      coefficient_summable := fun ν hν l q y hy =>
        (mixedSmall_actualCoefficient_sum G lamRoom R N W ν hν l q y hy).1
      coefficient_eq := fun ν hν l q y hy =>
        (mixedSmall_actualCoefficient_sum G lamRoom R N W ν hν l q y hy).2 }

end Hilbert16.MixedLayers
