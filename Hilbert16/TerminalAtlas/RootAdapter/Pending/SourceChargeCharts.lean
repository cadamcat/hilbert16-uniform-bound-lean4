import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ChartExistence
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableInstance
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedExistence
import Hilbert16.MixedLayers.SeparatedInstance
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.RawPackets.MixedForwardCohortSources
/-! # The charge charts which the source writes down

Comparable clocks have a chart from proportional or from separated clocks.
The replay on a refined flag reads which of the two constructions is used.
Source: `08-mixed.tex:209–517,1366–1423`, `04-calculus.tex:1107–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers Hilbert16.LocalElimination

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K S} {word : List (Fin a)}

/-- The charge chart comes from proportional or from separated clocks.
Source: `08-mixed.tex:209–517`. -/
inductive MixedChargeChart.Source {A : PrimitiveFlagMap (.mixed S C) D} {G : MixedTreeCoefficients S}
    {c₀ : ℝ} : MixedChargeChart G c₀ word A → Prop
  | proportional (compatible : (mixedTreeSize G).Compatible C) (X : MixedComparableChart G c₀ word A) :
      Source (X.toChargeChart compatible)
  | separated (compatible : (mixedTreeSize G).Compatible C) (X : MixedSeparatedChart G c₀ word A) :
      Source (X.toChargeChart compatible)

/-- Comparable clocks have a charge chart of one of the two constructions,
with the canonical array. Source: `08-mixed.tex:209–517`. -/
theorem exists_charge_source (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus)
    (compatible : (mixedTreeSize G).Compatible C) (word : List (Fin a))
    (A : PrimitiveFlagMap (.mixed S C) D) (order : (mixedRegime A).order = .eq) :
    ∃ X : MixedChargeChart G (mixedRegime A).ratio word A, X.Source := by
  cases proportional : (mixedRegime A).proportional
  · obtain ⟨X⟩ := exists_mixedSeparatedChart G Q C compatible word _ order proportional A rfl
    exact ⟨_, .separated compatible X⟩
  · obtain ⟨X⟩ := exists_mixedComparableChart G Q C compatible word _ order proportional A rfl
    exact ⟨_, .proportional compatible X⟩

#print axioms exists_charge_source

end Hilbert16.MixedLayers
