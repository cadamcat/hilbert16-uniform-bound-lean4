import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ChargeRooms
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.PassageExistence
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.Pending.MixedChartPieces
import Hilbert16.MixedLayers.Pending.RegimeFacts
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagChartExtensionExists
/-!
# Existence of comparable chart choices

Source: `08-mixed.tex:100–517`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- Every comparable proportional substitution admits a chart choice: the passage
continues (`exists_mixedComparablePassage`), the chart data exist (as
`nonempty_layerChartData`), the charge values are holomorphic on rooms whose inverse
clock radius depends on the charge only (the outside products of a cluster have no
pole on a fixed bidisk, with bound `K^{(ν)} K_*^{r+1}/r!`, summed against the tree
majorants; on the wide rooms the charge values are bounded for clock-weighted
exponentials of modulus at most one, since they depend on the ordinary input only
through the coefficient point, the detuning and `Θ`), the reference free inputs
eventually lie in the free domain (`L → ∞` and `W/L → c₀` uniformly on the chart
ball), a chart ball is a radius inside the ordinary domain, the detuning at the base point
is below half its room bound, and the clocks are
proportional at the positive ratio (`mixedRegime_proportional`, `mixedRegime_ratio_pos`);
the charge expansion is the tree expansion (`P.tree_expansion`) regrouped by clusters
(`Q.clustered`), with the charges at least `N` bounded by the high-residue estimate
`K_N K_*^{r+1}/r! e^{-N Re L}` summed against the tree majorants.
Source: `08-mixed.tex:209–517`. -/
theorem exists_mixedComparableChart {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime)
    (hreg : reg.order = .eq) (hprop : reg.proportional = true)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    Nonempty (MixedComparableChart G reg.ratio word A) := by
  classical
  have hc₀ : 0 < reg.ratio := mixedRegime_ratio_pos hreg hA
  have hrates := mixedRegime_rates_pos hreg hA
  have hcc : ∀ {r : ℕ} {primary : Fin r → PrimaryCombination D} (c : ClockExpression D r primary),
      clockCoefficients c = clockCoefficient c := fun c => by cases c <;> rfl
  have hprop' : clockCoefficients (A.clockExpression 1) = reg.ratio • clockCoefficients (A.clockExpression 0) := by
    rw [hcc, hcc]; exact mixedRegime_proportional hprop hA
  obtain ⟨E⟩ := nonempty_flagChartExtension D
  obtain ⟨Y⟩ := nonempty_mixedChartData A E
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_mixedChartData_ordinaryDomain Y) _
    (germ_mem_mixedChartData_ordinaryDomain Y)
  obtain ⟨P⟩ := exists_mixedComparablePassage G Q hc₀ hrates (mixedRegime_fast_rates hreg hA)
  obtain ⟨M, hMb⟩ := exists_mixedChargeRooms G Q C hC word hc₀ hrates (mixedRegime_fast_rates hreg hA) A hprop' Y
  have hr : 0 < ε / 4 := by positivity
  exact ⟨{
    baseExtension := E
    baseData := Y
    radius := ε / 4
    radius_pos := hr
    ball_inside := by rw [show 4 * (ε / 4) = ε by ring]; exact hball
    passage := P
    baseRooms := M
    reference := mixed_reference_free hC E Y (ε / 4) hr P hprop'
    nodes_pos := Fin.pos (mixedLeadNode A)
    ratio_pos := hc₀
    rates_pos := hrates
    fast_rates := mixedRegime_fast_rates hreg hA
    detuning_base := hMb
    proportional := hprop'
    expansion := mixed_charge_expansion G Q C hC word hc₀ hrates (mixedRegime_fast_rates hreg hA) A hprop' Y P M }⟩

end Hilbert16.MixedLayers
