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
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedRawJetFacts
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Chart choices of comparable proportional passages

A chart choice of a comparable proportional substitution: base chart data on a complex ball of
radius `4r`, the continued passage, room data of the charge presentations of the cluster recipe,
the reference condition, the proportionality of the clocks and the charge expansion of the
passage; its box room and terminal values. It is turned into a charge chart (`toChargeChart`,
ComparableInstance.lean), whose flag dispersal gives the packets.

Source: `08-mixed.tex:438–517,1138–1423`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} {E : FlagChartExtension D}

/-- The chart choice of a comparable proportional substitution: a flag chart
extension and holomorphic chart data on a complex ball of radius `4 r` (the raw functions
live on their restriction to the ball of radius `r`, leaving room for Cauchy estimates), the continued passage, room data for every
main charge of the cluster recipe of the word, the reference condition, a chart ball,
the proportionality of the clocks, and the charge expansion of the passage jet: below any
charge `N` it is the sum of the charge parts up to `e^{-(N - ε) Re L}`, where `‖L‖ ≤ (Re L)^σ` (every `σ`; the leading fringe
lies there, and on the logarithmic sector alone the charges just above `N` carry powers of `L` that `e^{ε Re L}` does not
absorb). -/
structure MixedComparableChart (G : MixedTreeCoefficients S) (c₀ : ℝ) (word : List (Fin a))
    (A : PrimitiveFlagMap (.mixed S C) D) where
  baseExtension : FlagChartExtension D
  baseData : MixedChartData A baseExtension
  radius : ℝ
  radius_pos : 0 < radius
  ball_inside : Metric.ball (fun j => (b j : ℂ)) (4 * radius) ⊆ baseData.ordinaryDomain
  passage : MixedComparablePassage G c₀
  baseRooms : MixedChargeRooms G baseData
    (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀
  reference : ∀ᶠ q in atTop, (fun j => D.reference q (Fin.natAdd n j)) ∈
    mixedFreeDomain passage (baseData.restrict radius radius_pos)
  nodes_pos : 0 < m
  ratio_pos : 0 < c₀
  /-- The limiting rates are positive at the ratio (`mixedRegime_rates_pos`; the room producer
  `exists_mixedChargeRooms` assumes the same). Source: `08-mixed.tex:345–360`. -/
  rates_pos : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j
  /-- The fast rates at the ratio are at least the fast lower rate (`mixedRegime_fast_rates`; the passage, the rooms and
  the admissibility of the recipe assume it). Source: `08-mixed.tex:487–493`. -/
  fast_rates : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j
  detuning_base : ‖mixedDetuning baseData c₀ (fun j => (b j : ℂ))‖ < baseRooms.detuningBound / 2
  proportional : clockCoefficients (A.clockExpression 1) = c₀ • clockCoefficients (A.clockExpression 0)
  expansion : ∀ (N ε : ℝ) (σ : ℕ), 0 < ε → ∃ K₁ L₀ δ₁ : ℝ, 0 < δ₁ ∧ ∀ x ∈ mixedCentralDomain passage baseData,
    (∀ ν (hν : 0 ≤ ν), ν ∈ mixedMainChargeSet S c₀ → ν < N →
      x ∈ (baseRooms.presentation ν hν).extractDomain 0) →
    L₀ ≤ ((baseData.point x).1.1).re → ‖(baseData.point x).1.1‖ ≤ ((baseData.point x).1.1).re ^ σ →
    ‖(baseData.point x).1.2 - (c₀ : ℂ) * (baseData.point x).1.1‖ ≤ δ₁ * ‖(baseData.point x).1.1‖ →
    |((baseData.point x).1.2 - (c₀ : ℂ) * (baseData.point x).1.1).re| ≤ δ₁ * ((baseData.point x).1.1).re →
    ‖mixedComplexJet passage C word (baseData.point x) -
        ∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N}, baseRooms.chargePart ν x‖ ≤
      K₁ * Real.exp (-((N - ε) * ((baseData.point x).1.1).re))


namespace MixedComparableChart

variable {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The chart extension of the raw functions: the base extension on the ball of radius `r`. -/
def extension (X : MixedComparableChart G c₀ word A) : FlagChartExtension D :=
  X.baseExtension.restrict X.radius X.radius_pos

/-- The chart data of the raw functions. -/
def data (X : MixedComparableChart G c₀ word A) : MixedChartData A X.extension :=
  X.baseData.restrict X.radius X.radius_pos

/-- The room data of the raw functions. -/
def rooms (X : MixedComparableChart G c₀ word A) :
    MixedChargeRooms G X.data (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ :=
  X.baseRooms.restrict X.radius X.radius_pos

/-- The ordinary points of the chart data in the chart ball whose coefficient point lies in the input box and
whose detuning is below half its bound. -/
def boxRoom (X : MixedComparableChart G c₀ word A) : Set (ComplexSpace n) :=
  (X.data.ordinaryDomain ∩ Metric.ball (fun j => (b j : ℂ)) X.radius) ∩ {w | (mixedComplexLayout C (fun j => (X.data.bounded j).value w)).2 ∈
    mixedCoefficientBox S (mixedTreeSize G).amplitude (mixedTreeSize G).inputRadius
      (mixedTreeSize G).parameterRadius ∧ ‖mixedDetuning X.data c₀ w‖ < X.rooms.detuningBound / 2}

/-- The terminal value at an exponent tuple: the band-`m` extraction of the presentation
of its charge at a complex ordinary point (zero for a negative charge). -/
def leafValue (X : MixedComparableChart G c₀ word A) (e : Space m) (w : ComplexSpace n) : ℂ :=
  if hν : 0 ≤ mixedLeadCharge A e then
    (X.rooms.presentation _ hν).extract m le_rfl e (Fin.append w (0 : ComplexSpace k))
  else 0

end MixedComparableChart

end Hilbert16.MixedLayers
