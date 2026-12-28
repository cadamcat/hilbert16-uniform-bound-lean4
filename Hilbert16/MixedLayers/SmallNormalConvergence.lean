import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.MassFiberMoment
import Hilbert16.MixedLayers.Pending.NormalSeriesFiniteDim
import Hilbert16.MixedLayers.Pending.NormalSeriesPi
import Hilbert16.MixedLayers.Pending.SmallNormalRoom
import Hilbert16.MixedLayers.Pending.SmallRatioRadiusOne
import Hilbert16.MixedLayers.Pending.SmallSeparatedScalarBound
import Hilbert16.MixedLayers.Pending.SmallSeparatedTermAnalytic
import Hilbert16.MixedLayers.Pending.SmallSeparatedWeightedBound
import Hilbert16.MixedLayers.Pending.SmallWeightRoomNorm
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallResidueDefs
/-! # Analyticity of the original small-slope separated coefficients -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Normal convergence on a fixed ordinary room, with the original coefficient sum preserved.
Source: `08-mixed.tex:306–325,529–565,737–753,1368–1400`. -/
theorem mixedSmallNormalCoefficients {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (G : MixedTreeCoefficients S) (lamRoom : ℝ) (hlam : 64 ≤ lamRoom)
    (R : MixedSmallResidueCalculus) (J : MixedSmallCostControl S) (P : MixedSmallDiskControl S)
    (Z : MixedSmallCoefficientBounds S)
    (hscale : ∀ (T : OrderedMixedTree S) (z : ℂ) (x : MixedCoefficientPoint S),
      T.weight (z • x.1, z • x.2.1, x.2.2.1, x.2.2.2) =
        z ^ (∑ p, additiveFastDegree (T.index p)) * T.weight x)
    (hdegree : ∀ T : OrderedMixedTree S, T.eventCount ≤ ∑ p, additiveFastDegree (T.index p)) :
    MixedSmallNormalCoefficients G lamRoom := by
  have hmoment : ∀ q : ℕ, Summable (mixedMassMomentMajorant G q) := by
    intro q
    exact (mass_fiber_moment_summable
      (fun T : OrderedMixedTree S => G.majorant T / (T.eventCount.factorial : ℝ))
      (fun T => T.mass) (fun T => div_nonneg (G.majorant_nonnegative T) (by positivity))
      G.summable G.ratio G.ratio_positive G.ratio_small G.geometric q).1
  have hweight := mixedTree_weight_small_room_bound G lamRoom hlam hscale hdegree
  have hscalar := mixedSmall_separated_scalar_bound R J P Z (mixedSmall_ratioRadius_le_one S)
  obtain ⟨hmajorant0, hnormal⟩ := mixedSmall_separated_normal_bound G lamRoom hlam P Z hweight hscalar
  have hsum : ∀ ν e, Summable (mixedSmallSeparatedMajorant G ν e) := by
    intro ν e
    exact (hmoment (mixedSmallLaurentOrder S ν e)).mul_left _
  have hroom := mixedSmall_coefficientRoom_spec G lamRoom hlam
  have hanalytic : ∀ ν : ℝ, 0 ≤ ν → ∀ B l e,
      AnalyticOnNhd ℂ (mixedTreeSeparatedSum 0 ν B l e) (mixedSmallCoefficientRoom G lamRoom) ∧
      ∀ x ∈ mixedSmallCoefficientRoom G lamRoom,
        ‖mixedTreeSeparatedSum 0 ν B l e x‖ ≤ ∑' T : OrderedMixedTree S,
          mixedSmallSeparatedMajorant G ν e T := by
    intro ν hν B l e
    have hf := normalSeries_finiteDimensional_analytic_bound
      (fun d U hU f v hv hv0 hf hb => normalSeries_pi_analytic_bound hU f v hv hv0 hf hb)
      hroom.1 (fun T : OrderedMixedTree S => mixedSmallSeparatedTreeTerm ν B l e T)
      (mixedSmallSeparatedMajorant G ν e) (hsum ν e) (hmajorant0 ν e)
      (fun T => mixedSmall_separatedTerm_analytic G lamRoom hroom.2 ν B l e T)
      (fun T x hx => hnormal ν hν B l e T x hx)
    have hfun : (fun x => ∑' T : OrderedMixedTree S, mixedSmallSeparatedTreeTerm ν B l e T x) =
        mixedTreeSeparatedSum 0 ν B l e := by
      funext x
      rfl
    refine ⟨hfun ▸ hf.1, ?_⟩
    intro x hx
    simpa only [mixedSmallSeparatedTreeTerm, mixedTreeSeparatedSum] using hf.2 x hx
  exact
    { factor_large := hlam
      room_open := hroom.1
      room_inside := hroom.2
      moment_summable := hmoment
      majorant_nonnegative := hmajorant0
      majorant_summable := hsum
      normal_bound := hnormal
      analytic := fun ν hν B l e => (hanalytic ν hν B l e).1
      bounded := fun ν hν B l e => (hanalytic ν hν B l e).2 }

end Hilbert16.MixedLayers
