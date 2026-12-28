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
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.ComparableFactorAnalytic
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# The comparable mixed presentation at one charge

The room keeps the ordinary input in the chart data, the coefficient point in the
doubled tree box, `|Θ| < 1/4`, the inverse clock below the cluster radius `ρ` and
the detuning below `H_b`; on it the charge value of an admissible complex recipe
is holomorphic, which is the presentation's analyticity datum.

Source: `08-mixed.tex:438–517`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} {E : FlagChartExtension D}

/-- The room of the charge-`ν` presentation. -/
def mixedRoom (G : MixedTreeCoefficients S) {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (c₀ : ℝ) (P : ℕ) (ρ Hb : ℝ) : Set ((Fin (P + m + 2) → ℂ) × ComplexSpace n) :=
  {y | y.2 ∈ Y.ordinaryDomain ∧
    (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2 ∈
      mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude) (5 / 4 * (mixedTreeSize G).inputRadius)
        (5 / 4 * (mixedTreeSize G).parameterRadius) ∧
    ‖mixedTheta Y P y‖ < 1 / 4 ∧ ‖y.1 ⟨P + 1, by omega⟩‖ < ρ ∧ ‖mixedDetuning Y c₀ y.2‖ < Hb}

/-- The wide room of the charge-`ν` presentation: `|Θ| < 1/2` and doubled bounds on
`h₀` and the detuning. -/
def mixedWideRoom (G : MixedTreeCoefficients S) {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (c₀ : ℝ) (P : ℕ) (ρ Hb : ℝ) : Set ((Fin (P + m + 2) → ℂ) × ComplexSpace n) :=
  {y | y.2 ∈ Y.ordinaryDomain ∧
    (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2 ∈
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
        (2 * (mixedTreeSize G).parameterRadius) ∧
    ‖mixedTheta Y P y‖ < 1 / 2 ∧ ‖y.1 ⟨P + 1, by omega⟩‖ < 2 * ρ ∧ ‖mixedDetuning Y c₀ y.2‖ < 2 * Hb}

/-- The flag presentation of a complex recipe at the charge `ν ≥ 0`, with `P + 1`
clock-weighted exponentials, given the holomorphy of its charge value on the room. -/
def mixedChargePresentation (G : MixedTreeCoefficients S) {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) (R : MixedComplexRecipe S) (c₀ ν : ℝ) (hν : 0 ≤ ν) (P : ℕ) (ρ Hb : ℝ)
    (hopen : IsOpen (mixedRoom G Y c₀ P ρ Hb))
    (hanalytic : AnalyticOnNhd ℂ (mixedRecipeChargeValue Y R c₀ ν P) (mixedRoom G Y c₀ P ρ Hb)) :
    FlagPresentation E where
  count := P + m + 2
  exponent := mixedExponent A ν P
  exponent_positive := mixedExponent_positive A hν P
  ordinaryDomain := Y.ordinaryDomain
  ordinaryDomain_open := isOpen_mixedChartData_ordinaryDomain Y
  ordinaryDomain_chart := fun _ hw => hw.1.1.1
  factor := mixedFactor Y ν P
  factor_analytic := analyticOnNhd_mixedFactor Y ν P
  room := mixedRoom G Y c₀ P ρ Hb
  room_open := hopen
  value := mixedRecipeChargeValue Y R c₀ ν P
  analytic := hanalytic

end Hilbert16.MixedLayers
