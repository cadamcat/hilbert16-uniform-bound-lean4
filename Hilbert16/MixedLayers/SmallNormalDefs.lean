import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
/-! # Normal convergence of the original small-slope coefficient sums -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- The fixed mass-moment order controlling a Laurent coefficient.
Source: `08-mixed.tex:529–565,742–753`. -/
def mixedSmallLaurentOrder (S : MixedSpec) (ν : ℝ) (e : ℤ) : ℕ :=
  e.toNat + 2 * mixedSmallClusterBound S ν

/-- The ordinary coefficient box before selecting its numerical shrink factor.
Source: `08-mixed.tex:306–325,737–753,1426–1491`. -/
def mixedSmallCoefficientRoom {S : MixedSpec} (G : MixedTreeCoefficients S) (lamRoom : ℝ) :
    Set (MixedCoefficientPoint S) :=
  mixedCoefficientBox S (2 * G.amplitude / lamRoom) (2 * G.inputRadius / lamRoom)
    (2 * G.parameterRadius / lamRoom)

/-- The nonnegative tree majorant with one fixed moment of the tree mass.
Source: `08-mixed.tex:306–325,742–753`. -/
def mixedMassMomentMajorant {S : MixedSpec} (G : MixedTreeCoefficients S) (q : ℕ)
    (T : OrderedMixedTree S) : ℝ :=
  G.majorant T / (T.eventCount.factorial : ℝ) * (1 + (T.mass : ℝ)) ^ q

/-- The fixed-charge part of the separated coefficient bound.
Source: `08-mixed.tex:529–565,742–753`. -/
def mixedSmallSeparatedConstant (S : MixedSpec) (ν : ℝ) (e : ℤ) : ℝ :=
  (mixedSmallClusterBound S ν : ℝ) * mixedSmallComponentPrefactor S ν /
    mixedSmallRatioRadius S ^ mixedSmallLaurentOrder S ν e

/-- A uniform majorant for one original separated tree coefficient on the smaller ordinary box.
Source: `08-mixed.tex:306–325,529–565,742–753`. -/
def mixedSmallSeparatedMajorant {S : MixedSpec} (G : MixedTreeCoefficients S)
    (ν : ℝ) (e : ℤ) (T : OrderedMixedTree S) : ℝ :=
  (mixedSmallSeparatedConstant S ν e * mixedSmallResidueBase S) *
    mixedMassMomentMajorant G (mixedSmallLaurentOrder S ν e) T

/-- Exactly the summand of the original separated coefficient at limiting slope zero.
Source: `08-mixed.tex:529–565,737–753`. -/
def mixedSmallSeparatedTreeTerm {S : MixedSpec} (ν : ℝ) (B : ℚ) (l : ℕ) (e : ℤ)
    (T : OrderedMixedTree S) (x : MixedCoefficientPoint S) : ℂ := by
  classical
  exact if ν ∈ mixedMainCharges T.cost 0 then
    T.weight x * mixedSeparatedCoefficient T.cost 0 ν B l e else 0

/-- Normal bounds and analyticity of the original separated coefficient array.
Source: `08-mixed.tex:737–753,1368–1400`. -/
structure MixedSmallNormalCoefficients {S : MixedSpec} (G : MixedTreeCoefficients S) (lamRoom : ℝ) : Prop where
  /-- Source: `08-mixed.tex:306–325,1426–1491`. -/
  factor_large : 64 ≤ lamRoom
  /-- Source: `08-mixed.tex:737–753,1368–1400`. -/
  room_open : IsOpen (mixedSmallCoefficientRoom G lamRoom)
  /-- Source: `08-mixed.tex:306–325,742–753`. -/
  room_inside : mixedSmallCoefficientRoom G lamRoom ⊆
    mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius)
  /-- Source: `08-mixed.tex:742–753`. -/
  moment_summable : ∀ q : ℕ, Summable (mixedMassMomentMajorant G q)
  /-- Source: `08-mixed.tex:742–753`. -/
  majorant_nonnegative : ∀ ν e (T : OrderedMixedTree S), 0 ≤ mixedSmallSeparatedMajorant G ν e T
  /-- Source: `08-mixed.tex:742–753`. -/
  majorant_summable : ∀ ν e, Summable (mixedSmallSeparatedMajorant G ν e)
  /-- Source: `08-mixed.tex:737–753`. -/
  normal_bound : ∀ ν : ℝ, 0 ≤ ν → ∀ B l e (T : OrderedMixedTree S),
    ∀ x ∈ mixedSmallCoefficientRoom G lamRoom,
    ‖mixedSmallSeparatedTreeTerm ν B l e T x‖ ≤ mixedSmallSeparatedMajorant G ν e T
  /-- Source: `08-mixed.tex:737–753,1368–1400`. -/
  analytic : ∀ ν : ℝ, 0 ≤ ν → ∀ B l e,
    AnalyticOnNhd ℂ (mixedTreeSeparatedSum 0 ν B l e) (mixedSmallCoefficientRoom G lamRoom)
  /-- Source: `08-mixed.tex:737–753,1368–1400`. -/
  bounded : ∀ ν : ℝ, 0 ≤ ν → ∀ B l e, ∀ x ∈ mixedSmallCoefficientRoom G lamRoom,
    ‖mixedTreeSeparatedSum 0 ν B l e x‖ ≤ ∑' T : OrderedMixedTree S, mixedSmallSeparatedMajorant G ν e T

end Hilbert16.MixedLayers
