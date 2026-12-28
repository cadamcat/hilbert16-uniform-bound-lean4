import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
/-! # Normally summed actual small-damping functions -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- The unchanged slow-exponential index and original tree index.
Source: `08-mixed.tex:691–705,724–753`. -/
abbrev MixedSmallActualIndex (S : MixedSpec) := ℕ × OrderedMixedTree S

/-- A fixed-charge scalar before the original geometric mass majorant.
Source: `08-mixed.tex:562–565,737–753`. -/
def mixedSmallActualScale (S : MixedSpec) (ν : ℝ) : ℝ :=
  (mixedSmallClusterBound S ν : ℝ) * mixedSmallComponentPrefactor S ν * mixedSmallResidueBase S

/-- A uniform majorant on the slow-exponential disk, independent of the ratio and ordinary point.
Source: `08-mixed.tex:691–705,737–753`. -/
def mixedSmallActualMajorant {S : MixedSpec} (G : MixedTreeCoefficients S) (ν : ℝ)
    (i : MixedSmallActualIndex S) : ℝ :=
  mixedSmallActualScale S ν * (G.majorant i.2 / (i.2.eventCount.factorial : ℝ)) * (1 / 2 : ℝ) ^ i.1

/-- One actual term after extracting the fixed inverse-ratio and slow-exponential prefactors.
Source: `08-mixed.tex:529–553,691–705,724–753`. -/
def mixedSmallActualTerm (S : MixedSpec) (ν : ℝ) (l : ℕ) (i : MixedSmallActualIndex S)
    (w : ℂ × (ℂ × MixedCoefficientPoint S)) : ℂ := by
  classical
  exact (if ν ∈ mixedMainCharges i.2.cost 0 then
    i.2.weight w.2.2 * mixedSmallRegularized S ν i.2 (mixedSmallSlopeIndex S ν i.1) l w.1 else 0) * w.2.1 ^ i.1

/-- The actual normal sum on transverse inverse-ratio sectors.
Source: `08-mixed.tex:724–753`. -/
def mixedSmallActualSum (S : MixedSpec) (ν : ℝ) (l : ℕ)
    (w : ℂ × (ℂ × MixedCoefficientPoint S)) : ℂ :=
  ∑' i : MixedSmallActualIndex S, mixedSmallActualTerm S ν l i w

/-- The joint sector and bounded-argument room used by the actual sum.
Source: `08-mixed.tex:691–705,724–753`. -/
def mixedSmallActualRoom {S : MixedSpec} (G : MixedTreeCoefficients S) (lamRoom : ℝ) :
    Set (ℂ × (ℂ × MixedCoefficientPoint S)) :=
  {w | w.1 ∈ mixedSmallTransverse ∧ w.2 ∈ mixedSmallDampingRoom G lamRoom}

/-- Formal coefficients are sums of the individual analytic germs, without extending the sum at zero.
Source: `08-mixed.tex:737–768`. -/
def mixedSmallActualCoefficient (S : MixedSpec) (ν : ℝ) (l q : ℕ)
    (y : ℂ × MixedCoefficientPoint S) : ℂ :=
  ∑' i : MixedSmallActualIndex S,
    iteratedDeriv q (fun h => mixedSmallActualTerm S ν l i (h, y)) 0 / (q.factorial : ℂ)

/-- Normal bounds on actual functions and fixed formal coefficients of the original residue array.
Source: `08-mixed.tex:691–705,724–768`. -/
structure MixedSmallNormalActual {S : MixedSpec} (G : MixedTreeCoefficients S) (lamRoom : ℝ) : Prop where
  /-- Source: `08-mixed.tex:737–753`. -/
  majorant_nonnegative : ∀ ν i, 0 ≤ mixedSmallActualMajorant G ν i
  /-- Source: `08-mixed.tex:737–753`. -/
  majorant_summable : ∀ ν, Summable (mixedSmallActualMajorant G ν)
  /-- Source: `08-mixed.tex:742–753`. -/
  moments : ∀ ν q, Summable (fun i : MixedSmallActualIndex S =>
    mixedSmallActualMajorant G ν i * (1 + (i.2.mass : ℝ)) ^ q)
  /-- Source: `08-mixed.tex:742–753`. -/
  mass_fiber : ∀ ν (M : ℕ), (∑' i : MixedSmallActualIndex S,
    if i.2.mass = M then mixedSmallActualMajorant G ν i else 0) ≤
      (2 * mixedSmallActualScale S ν) * G.ratio ^ M
  /-- Source: `08-mixed.tex:724–753`. -/
  room_open : IsOpen (mixedSmallActualRoom G lamRoom)
  /-- Source: `08-mixed.tex:724–753`. -/
  analytic : ∀ ν : ℝ, 0 ≤ ν → ∀ l,
    AnalyticOnNhd ℂ (mixedSmallActualSum S ν l) (mixedSmallActualRoom G lamRoom)
  /-- Source: `08-mixed.tex:724–753`. -/
  bounded : ∀ ν : ℝ, 0 ≤ ν → ∀ l w, w ∈ mixedSmallActualRoom G lamRoom →
    ‖mixedSmallActualSum S ν l w‖ ≤ ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i
  /-- Source: `08-mixed.tex:724–753`. -/
  term_cone : ∀ ν : ℝ, 0 ≤ ν → ∀ l i w, w ∈ mixedSmallActualRoom G lamRoom →
    ‖mixedSmallActualTerm S ν l i w‖ ≤ mixedSmallActualMajorant G ν i
  /-- Source: `08-mixed.tex:737–746`. -/
  term_disk : ∀ ν : ℝ, 0 ≤ ν → ∀ l i y, y ∈ mixedSmallDampingRoom G lamRoom →
    AnalyticOnNhd ℂ (fun h => mixedSmallActualTerm S ν l i (h, y))
      (Metric.closedBall (0 : ℂ) (mixedSmallRatioRadius S / (1 + (i.2.mass : ℝ)))) ∧
    ∀ h, ‖h‖ ≤ mixedSmallRatioRadius S / (1 + (i.2.mass : ℝ)) →
      ‖mixedSmallActualTerm S ν l i (h, y)‖ ≤ mixedSmallActualMajorant G ν i
  /-- Source: `08-mixed.tex:737–753`. -/
  coefficient_summable : ∀ ν : ℝ, 0 ≤ ν → ∀ l q y, y ∈ mixedSmallDampingRoom G lamRoom →
    Summable (fun i : MixedSmallActualIndex S =>
      iteratedDeriv q (fun h => mixedSmallActualTerm S ν l i (h, y)) 0 / (q.factorial : ℂ))
  /-- Source: `08-mixed.tex:737–753,1166–1183`. -/
  coefficient_eq : ∀ ν : ℝ, 0 ≤ ν → ∀ l q y, y ∈ mixedSmallDampingRoom G lamRoom →
    mixedSmallActualCoefficient S ν l q y =
      mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q) y

end Hilbert16.MixedLayers
