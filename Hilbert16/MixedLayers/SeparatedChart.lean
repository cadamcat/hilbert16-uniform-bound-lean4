import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Chart choices of separated comparable passages

Source: `08-mixed.tex:209–517,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The chart choice of a comparable substitution without proportional clocks: base chart data on a ball of
radius `4r`, the continued passage, separated room data for the jet of the separated recipe, the reference
condition, the leading structure of the clocks and of the detuning, and the charge expansion of the passage. -/
structure MixedSeparatedChart (G : MixedTreeCoefficients S) (c₀ : ℝ) (word : List (Fin a))
    (A : PrimitiveFlagMap (.mixed S C) D) where
  baseExtension : FlagChartExtension D
  baseData : MixedChartData A baseExtension
  radius : ℝ
  radius_pos : 0 < radius
  ball_inside : Metric.ball (fun j => (b j : ℂ)) (4 * radius) ⊆ baseData.ordinaryDomain
  passage : MixedComparablePassage G c₀
  baseRooms : MixedSepChargeRooms G baseData (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀
  reference : ∀ᶠ q in atTop, (fun j => D.reference q (Fin.natAdd n j)) ∈
    mixedFreeDomain passage (baseData.restrict radius radius_pos)
  nodes_pos : 0 < m
  ratio_pos : 0 < c₀
  clock_lead : ∀ (i : Fin 2) (l : Fin m), l < mixedLeadNode A → clockCoefficients (A.clockExpression i) l = 0
  detuning_lead : mixedLeadNode A < mixedDetuningNode A c₀
  detuning_coeff : mixedDetuningLeadCoeff A c₀ ≠ 0
  expansion : ∀ (N ε : ℝ) (σ : ℕ), 0 < ε → ∃ K₁ L₀ δ₁ : ℝ, 0 < δ₁ ∧ ∀ x ∈ mixedCentralDomain passage baseData,
    (∀ ν (hν : 0 ≤ ν), ν ∈ mixedMainChargeSet S c₀ → ν < N → x ∈ (baseRooms.presentation ν hν).extractDomain 0) →
    L₀ ≤ ((baseData.point x).1.1).re → ‖(baseData.point x).1.1‖ ≤ ((baseData.point x).1.1).re ^ σ →
    ‖(baseData.point x).1.2 - (c₀ : ℂ) * (baseData.point x).1.1‖ ≤ δ₁ * ‖(baseData.point x).1.1‖ →
    |((baseData.point x).1.2 - (c₀ : ℂ) * (baseData.point x).1.1).re| ≤ δ₁ * ((baseData.point x).1.1).re →
    ‖mixedComplexJet passage C word (baseData.point x) -
        ∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N},
          (if hν : 0 ≤ ν then (baseRooms.presentation ν hν).chargePart x else 0)‖ ≤
      K₁ * Real.exp (-((N - ε) * ((baseData.point x).1.1).re))

namespace MixedSeparatedChart

variable (X : MixedSeparatedChart G c₀ word A)

/-- The box room: ordinary points of the restricted chart data in the chart ball whose coefficient point lies in
the input box. -/
def boxRoom : Set (ComplexSpace n) :=
  ((X.baseData.restrict X.radius X.radius_pos).ordinaryDomain ∩ Metric.ball (fun j => (b j : ℂ)) X.radius) ∩
    {w | (mixedComplexLayout C (fun j => (X.baseData.bounded j).value w)).2 ∈
      mixedCoefficientBox S (mixedTreeSize G).amplitude (mixedTreeSize G).inputRadius (mixedTreeSize G).parameterRadius}

end MixedSeparatedChart

end Hilbert16.MixedLayers
