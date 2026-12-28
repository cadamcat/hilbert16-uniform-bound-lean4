import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.WeightedCurves.ChartColumns
import Hilbert16.MixedLayers.ChartExistence
import Hilbert16.MixedLayers.Comparable
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableInstance
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.Separated
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedExistence
import Hilbert16.MixedLayers.SeparatedInstance
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.WeightedCompatible
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
/-! # Concrete plan sources for mixed regime arrays

The actual charge or weighted chart retains its original dispersal and
restricted plan trace before smaller chart frames are selected. The array
remains the canonical regime array. Source: `08-mixed.tex:209–1225`; `04-calculus.tex:90–158`.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.MixedLayers

/-- The separated comparable terminal arrays are realized in every chart frame inside an own
one. Source: `08-mixed.tex:468–517,1138–1225`; `11-counting.tex:838–871`. -/
theorem mixed_separated_chartFramed_with_concretePlanSource {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime)
    (hreg : reg.order = .eq) (hprop : reg.proportional = false)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ChartFramedWithConcretePlanSource A word
      (mixedTerminalArray (fun _ => (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S reg.ratio)).restrict C) A) := by
  obtain ⟨X⟩ := exists_mixedSeparatedChart G Q C hC word reg hreg hprop A hA
  exact charge_chartFramed_with_concretePlanSource (X.toChargeChart hC) hC

/-- The proportional comparable terminal arrays are realized in every chart frame inside an own
one. Source: `08-mixed.tex:209–517,1138–1225`; `11-counting.tex:838–871`. -/
theorem mixed_comparable_proportional_chartFramed_with_concretePlanSource {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime)
    (hreg : reg.order = .eq) (hprop : reg.proportional = true)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ChartFramedWithConcretePlanSource A word
      (mixedTerminalArray (fun _ => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S reg.ratio)).restrict C) A) := by
  obtain ⟨X⟩ := exists_mixedComparableChart G Q C hC word reg hreg hprop A hA
  exact charge_chartFramed_with_concretePlanSource (X.toChargeChart hC) hC

/-- The small-slope terminal arrays are realized in every chart frame inside an own one.
Source: `08-mixed.tex:519–770,1138–1225`; `11-counting.tex:838–871`. -/
theorem mixed_small_chartFramed_with_concretePlanSource {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .lt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ChartFramedWithConcretePlanSource A word
      (mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A) := by
  obtain ⟨g⟩ := nonempty_mixedUnbalancedGeometry A 0 reg
    (by simpa [unbalancedMixedOrder] using hreg) hA
  obtain ⟨X, hX, _, _, _, _, _, sweeps⟩ :=
    exists_mixedSmallWeightedChart_over_geometry_columns G Q C hC word reg hreg A hA g
  rw [← hX]
  exact weighted_chartFramed_with_concretePlanSource X (.small G hC (hA ▸ hreg)) sweeps

/-- The fast-damping terminal arrays are realized in every chart frame inside an own one.
Source: `08-mixed.tex:771–1225`; `11-counting.tex:838–871`. -/
theorem mixed_fast_chartFramed_with_concretePlanSource {S : MixedSpec} (h : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedDampedSize G Φ).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .gt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ChartFramedWithConcretePlanSource A word
      (mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedFastRecipe C)) A) := by
  obtain ⟨g⟩ := nonempty_mixedUnbalancedGeometry A 1 reg
    (by simpa [unbalancedMixedOrder] using hreg) hA
  obtain ⟨X, hX, _, _, _, _, _, sweeps⟩ :=
    exists_mixedFastWeightedChart_over_geometry_columns h G Q Φ C hC word reg hreg A hA g
  have hframe : ChartFramedWithConcretePlanSource A word X.array :=
    weighted_chartFramed_with_concretePlanSource X (.fast h G Φ hC (hA ▸ hreg)) sweeps
  rw [hX] at hframe
  exact hframe

end Hilbert16.RawPackets
