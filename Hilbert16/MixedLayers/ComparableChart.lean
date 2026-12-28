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
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# The central raw function of a mixed passage at comparable slopes

Along a flag substitution both clocks are affine combinations of flag scales
with bounded analytic remainders, and the bounded arguments are analytic
ordinary functions; their holomorphic extensions near the closed ordinary ball
give a complex passage point of every complex independent input. Up to the
leading band the raw functions are the jets of the continued passage at that
point.

Source: `08-mixed.tex:100–305`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}

/-- The complexified clock and coefficient-point components of an ambient
direction of a mixed kernel. -/
def mixedDirection (v : MixedArguments S.left.count S.right.count S.ordinaryDimension) :
    (ℂ × ℂ) × MixedCoefficientPoint S :=
  let (L, W, e, d, z, η) := v
  (((L : ℂ), (W : ℂ)), (complexify e, complexify d, (z : ℂ), complexify η))

/-- The complexified layout of a complex ambient argument of a mixed kernel. -/
def mixedComplexLayout (C : MixedCertificate K S) (y : ComplexSpace a) : (ℂ × ℂ) × MixedCoefficientPoint S :=
  ∑ j, y j • mixedDirection (C.layout (Pi.single j 1))

/-- The complex jet of the continued passage along an ambient word, in the
complexified layout directions (outermost letter last applied). -/
def mixedComplexJet {G : MixedTreeCoefficients S} {c₀ : ℝ} (P : MixedComparablePassage G c₀)
    (C : MixedCertificate K S) : List (Fin a) → (ℂ × ℂ) × MixedCoefficientPoint S → ℂ
  | [] => Function.uncurry P.output
  | j :: rest => fun p =>
      fderiv ℂ (mixedComplexJet P C rest) p (mixedDirection (C.layout (Pi.single j 1)))

/-- The holomorphic ordinary data of mixed chart forms: the ordinary remainders
of two clock expressions and a bounded argument function, extended near the
closed ordinary ball. Source: `08-mixed.tex:100–305,1138–1155`. -/
structure MixedChartDataOfForms {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (clocks : Fin 2 → ClockExpression D r primary) (boundedArguments : Space n → Space a)
    (E : FlagChartExtension D) where
  clock : ∀ j : Fin 2, FlagOrdinaryExtension E (clockOrdinaryPart (clocks j))
  bounded : ∀ j : Fin a, FlagOrdinaryExtension E (fun t => boundedArguments t j)

/-- The holomorphic ordinary data of a mixed flag map: the chart data of its own
two clocks and its bounded arguments. Source: `08-mixed.tex:100–305,1138–1155`. -/
abbrev MixedChartData {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D)
    (E : FlagChartExtension D) :=
  MixedChartDataOfForms A.clockExpression A.boundedArguments E

namespace MixedChartData

variable {C : MixedCertificate K S} {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}

/-- The common complex ordinary domain of the chart data. -/
def ordinaryDomain (Y : MixedChartData A E) : Set (ComplexSpace n) :=
  E.domain ∩ (Y.clock 0).domain ∩ (Y.clock 1).domain ∩ ⋂ j, (Y.bounded j).domain

/-- The complex passage point of a complex independent input: the two complex
clocks and the complexified coefficient point of the bounded arguments. -/
def point (Y : MixedChartData A E) (x : ComplexSpace (n + k)) : (ℂ × ℂ) × MixedCoefficientPoint S :=
  ((flagComplexClock E (A.clockExpression 0) (Y.clock 0) x,
      flagComplexClock E (A.clockExpression 1) (Y.clock 1) x),
    (mixedComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart x))).2)

/-- The restriction of chart data to a restricted chart: the same values on the
ordinary domain cut by the complex ball of radius `ρ`. -/
def restrict (Y : MixedChartData A E) (ρ : ℝ) (hρ : 0 < ρ) : MixedChartData A (E.restrict ρ hρ) where
  clock := fun j => (Y.clock j).restrict ρ hρ
  bounded := fun j => (Y.bounded j).restrict ρ hρ

theorem mem_restrict_ordinaryDomain (Y : MixedChartData A E) (ρ : ℝ) (hρ : 0 < ρ) {w : ComplexSpace n} :
    w ∈ (Y.restrict ρ hρ).ordinaryDomain ↔ w ∈ Y.ordinaryDomain ∧ w ∈ Metric.ball (complexify b) ρ := by
  simp only [ordinaryDomain, restrict, FlagChartExtension.restrict, FlagOrdinaryExtension.restrict,
    Set.mem_inter_iff, Set.mem_iInter]
  tauto

theorem restrict_point (Y : MixedChartData A E) (ρ : ℝ) (hρ : 0 < ρ) : (Y.restrict ρ hρ).point = Y.point := rfl

end MixedChartData

/-- The domain of the central function: ordinary part in the data's domain, clocks
comparable and the coefficient point in the `5/4` tree box (the passage is holomorphic
on the doubled box, which leaves a margin for Cauchy estimates). -/
def mixedCentralDomain {G : MixedTreeCoefficients S} {c₀ : ℝ} (P : MixedComparablePassage G c₀)
    {C : MixedCertificate K S} {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) : Set (ComplexSpace (n + k)) :=
  {x | complexOrdinaryPart x ∈ Y.ordinaryDomain ∧
    (Y.point x).1 ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ∧
    (Y.point x).2 ∈ mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
      (5 / 4 * (mixedTreeSize G).inputRadius) (5 / 4 * (mixedTreeSize G).parameterRadius)}

end Hilbert16.MixedLayers
