import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.Weighted.Pending.GeometricMoments
/-! # Slow-exponential series and finite inverse-ratio charts -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- The fixed negative slow-exponential power extracted from a main charge.
Source: `08-mixed.tex:691–705`. -/
def mixedSmallSlopeShift (S : MixedSpec) (ν : ℝ) : ℕ :=
  ⌈(mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * ν⌉₊

/-- The B lattice after the fixed shift. Subtraction takes place in integers before division.
Source: `08-mixed.tex:691–705`. -/
def mixedSmallSlopeIndex (S : MixedSpec) (ν : ℝ) (m : ℕ) : ℚ :=
  (((m : ℤ) - (mixedSmallSlopeShift S ν : ℤ) : ℤ) : ℚ) / (mixedRateDenominator S : ℚ)

/-- The finite negative inverse-ratio power; at charge zero none is needed.
Source: `08-mixed.tex:529–538,691–705,737–753`. -/
def mixedSmallInverseShift (S : MixedSpec) (ν : ℝ) : ℕ := by
  classical
  exact if ν = 0 then 0 else 2 * mixedSmallClusterBound S ν

/-- The original Laurent exponent represented by a nonnegative inverse-ratio index.
Source: `08-mixed.tex:737–753,1166–1183`. -/
def mixedSmallInverseIndex (S : MixedSpec) (ν : ℝ) (q : ℕ) : ℤ :=
  (q : ℤ) - (mixedSmallInverseShift S ν : ℤ)

/-- A fixed inverse-ratio coefficient, summed normally in the slow exponential variable.
The extracted negative slow-exponential power remains outside this function.
Source: `08-mixed.tex:691–705,737–753`. -/
def mixedSmallDampingSeries (S : MixedSpec) (ν : ℝ) (l : ℕ) (e : ℤ)
    (y : ℂ × MixedCoefficientPoint S) : ℂ :=
  ∑' m : ℕ, mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m) l e y.2 * y.1 ^ m

/-- A fixed slow-exponential disk times the unchanged ordinary coefficient room.
Source: `08-mixed.tex:691–705,737–753`. -/
def mixedSmallDampingRoom {S : MixedSpec} (G : MixedTreeCoefficients S) (lamRoom : ℝ) :
    Set (ℂ × MixedCoefficientPoint S) :=
  {y | ‖y.1‖ < (1 / 2 : ℝ) ∧ y.2 ∈ mixedSmallCoefficientRoom G lamRoom}

/-- The finite optimal-polynomial shape before a numerical proportional cutoff is selected.
Its fixed negative inverse-ratio power remains an explicit prefactor.
Source: `08-mixed.tex:755–768,1166–1183`. -/
def mixedSmallFullPolynomial (S : MixedSpec) (ν : ℝ) (l J : ℕ)
    (w : ℂ × (ℂ × MixedCoefficientPoint S)) : ℂ :=
  ∑ q ∈ Finset.range (J + 1),
    mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q) w.2 * w.1 ^ q

/-- The geometric mass-moment scale of the original tree package.
Source: `08-mixed.tex:742–753`. -/
def mixedSmallMomentScale {S : MixedSpec} (G : MixedTreeCoefficients S) : ℝ :=
  (geometric_moment_factorial_bound G.ratio G.ratio_positive G.ratio_small).choose

/-- Actual finite-argument functions of the full small-damping chart and their unchanged Taylor data.
Source: `08-mixed.tex:691–705,737–768,1138–1183`. -/
structure MixedSmallChargeFunctions {S : MixedSpec} (G : MixedTreeCoefficients S) (lamRoom : ℝ) : Prop where
  /-- Source: `08-mixed.tex:691–705`. -/
  index_injective : ∀ ν, Function.Injective (mixedSmallSlopeIndex S ν)
  /-- Source: `08-mixed.tex:691–705`. -/
  supported : ∀ ν : ℝ, 0 ≤ ν → ∀ B l e x, mixedTreeSeparatedSum (S := S) 0 ν B l e x ≠ 0 →
    ∃ m : ℕ, B = mixedSmallSlopeIndex S ν m
  /-- Source: `08-mixed.tex:349–358,529–538,691–705`. -/
  zero_supported : ∀ B l e x, mixedTreeSeparatedSum (S := S) 0 0 B l e x ≠ 0 →
    l = 0 ∧ 0 ≤ e ∧ 0 ≤ (B : ℝ)
  /-- Source: `08-mixed.tex:691–705`. -/
  room_open : IsOpen (mixedSmallDampingRoom G lamRoom)
  /-- Source: `08-mixed.tex:691–705,737–753`. -/
  analytic : ∀ ν : ℝ, 0 ≤ ν → ∀ l e,
    AnalyticOnNhd ℂ (mixedSmallDampingSeries S ν l e) (mixedSmallDampingRoom G lamRoom)
  /-- Source: `08-mixed.tex:691–705,737–753`. -/
  bounded : ∀ ν : ℝ, 0 ≤ ν → ∀ l e y, y ∈ mixedSmallDampingRoom G lamRoom →
    ‖mixedSmallDampingSeries S ν l e y‖ ≤ 2 * ∑' T : OrderedMixedTree S,
      mixedSmallSeparatedMajorant G ν e T
  /-- Source: `08-mixed.tex:691–705,1157–1165`. -/
  coefficient : ∀ ν : ℝ, 0 ≤ ν → ∀ l e x, x ∈ mixedSmallCoefficientRoom G lamRoom → ∀ m : ℕ,
    iteratedDeriv m (fun z => mixedSmallDampingSeries S ν l e (z, x)) 0 / (m.factorial : ℂ) =
      mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m) l e x
  /-- Source: `08-mixed.tex:737–753`. -/
  gevrey : ∀ ν : ℝ, 0 ≤ ν → ∃ M K : ℝ, 0 < M ∧ 0 < K ∧ ∀ l q y,
    y ∈ mixedSmallDampingRoom G lamRoom →
    ‖mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q) y‖ ≤
      M * K ^ q * (q.factorial : ℝ)
  /-- Source: `08-mixed.tex:755–768,1166–1183`. -/
  polynomial_analytic : ∀ ν : ℝ, 0 ≤ ν → ∀ l J,
    AnalyticOnNhd ℂ (mixedSmallFullPolynomial S ν l J)
      {w | w.2 ∈ mixedSmallDampingRoom G lamRoom}
  /-- Source: `08-mixed.tex:1166–1183`. -/
  polynomial_coefficient : ∀ ν l J y q,
    iteratedDeriv q (fun h => mixedSmallFullPolynomial S ν l J (h, y)) 0 / (q.factorial : ℂ) =
      if q ≤ J then mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q) y else 0
  /-- Source: `08-mixed.tex:1166–1183`. -/
  polynomial_stable : ∀ ν l J J' y q, q ≤ J → q ≤ J' →
    iteratedDeriv q (fun h => mixedSmallFullPolynomial S ν l J (h, y)) 0 / (q.factorial : ℂ) =
      iteratedDeriv q (fun h => mixedSmallFullPolynomial S ν l J' (h, y)) 0 / (q.factorial : ℂ)
  /-- Source: `08-mixed.tex:691–705,1157–1183`. -/
  joint_coefficient : ∀ ν : ℝ, 0 ≤ ν → ∀ l J x, x ∈ mixedSmallCoefficientRoom G lamRoom → ∀ q m,
    iteratedDeriv m (fun z =>
      iteratedDeriv q (fun h => mixedSmallFullPolynomial S ν l J (h, (z, x))) 0 / (q.factorial : ℂ)) 0 /
        (m.factorial : ℂ) =
      if q ≤ J then mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m) l
        (mixedSmallInverseIndex S ν q) x else 0

end Hilbert16.MixedLayers
