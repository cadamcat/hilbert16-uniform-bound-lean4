import Mathlib.Algebra.BigOperators.Group.List.Basic
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.OrdinaryGerm
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorExtraction
/-!
# Positional product rules for ambient jets

Each derivative position is assigned to one of the two factors, preserving
the order within both resulting words. A list retains multiplicity when
equal coordinate labels occur. The actual ambient product rule gives the
corresponding finite Leibniz sum. Constant scalar coefficients are fixed
by normalized Taylor extraction, which in particular preserves the unit.
-/

noncomputable section

open Filter
open scoped Topology BigOperators

namespace Hilbert16.Retest

universe u v

/-- Ordered two-part positional partitions, including repetitions when
different positional assignments yield the same pair of words. -/
def derivativePartitions {α : Type u} : List α → List (List α × List α)
  | [] => [([], [])]
  | i :: word =>
      (derivativePartitions word).map (fun p => (i :: p.1, p.2)) ++
        (derivativePartitions word).map (fun p => (p.1, i :: p.2))

/-- Every derivative position has two independent factor choices. -/
theorem length_derivativePartitions {α : Type u} (word : List α) :
    (derivativePartitions word).length = 2 ^ word.length := by
  induction word with
  | nil => rfl
  | cons i word ih => simp [derivativePartitions, ih, pow_succ, Nat.mul_two]

variable {Context : Type v} {c d : OrdinaryChart Context} {n : ℕ}

namespace ChartGerm

/-- The finite ambient Leibniz rule retains the multiplicity of each
positional partition and the order of both derivative words. -/
theorem iteratedJet_mul (word : List (Fin c.dimension)) (f g : ChartGerm c) :
    iteratedJet word (f * g) =
      ((derivativePartitions word).map
        (fun p => iteratedJet p.1 f * iteratedJet p.2 g)).sum := by
  induction word with
  | nil => simp [iteratedJet, derivativePartitions]
  | cons i word ih =>
      change coordinateDerivativeHom i (iteratedJet word (f * g)) = _
      rw [ih, map_list_sum]
      simp [derivativePartitions, List.map_map, Function.comp_def, iteratedJet,
        coordinateDerivativeHom, coordinateDerivative_mul]

/-- The actual analytic germ derivative of a scalar constant vanishes. -/
@[simp]
theorem coordinateDerivative_constant (i : Fin c.dimension) (r : ℝ) :
    coordinateDerivative i (constantHom c r) = 0 := by
  apply germHom_injective c
  change ((fun z => fderiv ℝ (fun _ : Fin c.dimension → ℝ => r) z (Pi.single i 1)) :
    Germ (𝓝 c.point) ℝ) = 0
  simp only [fderiv_const_apply, zero_apply]
  rfl

/-- Scalar constant multiplication commutes with the ambient derivative. -/
theorem coordinateDerivative_constant_mul (i : Fin c.dimension) (r : ℝ) (f : ChartGerm c) :
    coordinateDerivative i (constantHom c r * f) =
      constantHom c r * coordinateDerivative i f := by
  rw [coordinateDerivative_mul, coordinateDerivative_constant, zero_mul, zero_add]

/-- Constant scalar factors pass through every finite ambient jet. -/
theorem iteratedJet_constant_mul (word : List (Fin c.dimension)) (r : ℝ) (f : ChartGerm c) :
    iteratedJet word (constantHom c r * f) = constantHom c r * iteratedJet word f := by
  induction word with
  | nil => rfl
  | cons i word ih =>
      change coordinateDerivative i (iteratedJet word (constantHom c r * f)) =
        constantHom c r * coordinateDerivative i (iteratedJet word f)
      rw [ih, coordinateDerivative_constant_mul]

/-- Only the empty derivative word has a nonzero constant-germ value. -/
theorem iteratedJet_constant (word : List (Fin c.dimension)) (r : ℝ) :
    iteratedJet word (constantHom c r) = if word = [] then constantHom c r else 0 := by
  classical
  induction word with
  | nil => simp [iteratedJet]
  | cons i word ih =>
      change coordinateDerivative i (iteratedJet word (constantHom c r)) = _
      rw [ih]
      by_cases hword : word = []
      · simp [hword]
      · simp [hword]

end ChartGerm

namespace OrdinaryChartMap

/-- Analytic coordinate pullback retains actual scalar constant germs. -/
@[simp]
theorem pullback_constantHom (φ : OrdinaryChartMap c d) (r : ℝ) :
    φ.pullback (ChartGerm.constantHom d r) = ChartGerm.constantHom c r := by
  apply ChartGerm.germHom_injective c
  rfl

/-- Every nonempty normalized Taylor jet vanishes on a scalar constant;
the empty word is the ordinary constant pullback. -/
theorem taylorJet_constant (φ : OrdinaryChartMap c d) (Δ : PositiveChartIncrements n c d)
    (word : List (FlagExponent n)) (r : ℝ) :
    φ.taylorJet Δ word (ChartGerm.constantHom d r) =
      if word = [] then ChartGerm.constantHom c r else 0 := by
  classical
  by_cases hword : word = []
  · subst word
    simp
  · rw [ite_eq_right hword]
    change (∑ assignment : Fin word.length → Fin d.dimension,
      φ.weightedJet (List.ofFn assignment) (Δ.slotWeight word assignment)
        (ChartGerm.constantHom d r)) = 0
    apply Finset.sum_eq_zero
    intro assignment _
    have hslots : List.ofFn assignment ≠ [] := by
      intro h
      have hlength : word.length = 0 := by
        simpa only [List.length_ofFn, List.length_nil] using congrArg List.length h
      exact hword (List.length_eq_zero_iff.mp hlength)
    change Δ.slotWeight word assignment *
      φ.pullback (ChartGerm.iteratedJet (List.ofFn assignment) (ChartGerm.constantHom d r)) = 0
    simp [ChartGerm.iteratedJet_constant, hslots]

/-- If every coefficient is an actual scalar constant germ, ordinary
coordinate increments change none of them. All nonempty contributions
vanish before the finite collision sums are grouped. -/
theorem taylorTransportHom_constant_coeff (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (a : CoefficientArray n (ChartGerm d))
    (hconstant : ∀ g, ∃ r : ℝ, a.coeff g = ChartGerm.constantHom d r)
    (g : FlagExponent n) :
    (φ.taylorTransportHom Δ a).coeff g = φ.pullback (a.coeff g) := by
  classical
  change extractTaylorCoefficient a.prefixLeftFinite Δ.prefixLeftFinite Δ.support_positive
    (fun p => φ.taylorJet Δ p.2 (a.coeff p.1)) g = _
  unfold extractTaylorCoefficient
  calc
    _ = φ.taylorJet Δ [] (a.coeff g) := by
      apply Finset.sum_eq_single (g, [])
      · intro p hp hne
        have hfiber : p ∈ taylorCoefficientFiber (Function.support a.coeff) Δ.support g := by
          simpa using hp
        obtain ⟨r, hr⟩ := hconstant p.1
        rw [hr, taylorJet_constant]
        have hword : p.2 ≠ [] := by
          intro hw
          apply hne
          have hraw : p.1 = g := by simpa [hw] using hfiber.2.2
          exact Prod.ext hraw hw
        rw [ite_eq_right hword]
      · intro hnot
        have hzero : a.coeff g = 0 := by
          by_contra hne
          apply hnot
          have hfiber : (g, []) ∈
              taylorCoefficientFiber (Function.support a.coeff) Δ.support g :=
            ⟨hne, by simp, by simp⟩
          simpa using hfiber
        simp only [hzero, map_zero]
    _ = φ.pullback (a.coeff g) := by rw [taylorJet_nil]; rfl

/-- The normalized Taylor extraction preserves the formal array unit. -/
@[simp]
theorem taylorTransportHom_one (φ : OrdinaryChartMap c d) (Δ : PositiveChartIncrements n c d) :
    φ.taylorTransportHom Δ 1 = 1 := by
  classical
  apply CoefficientArray.ext
  funext g
  have hconstant : ∀ h, ∃ r : ℝ,
      (1 : CoefficientArray n (ChartGerm d)).coeff h = ChartGerm.constantHom d r := by
    intro h
    refine ⟨if h = 0 then 1 else 0, ?_⟩
    by_cases hh : h = 0 <;> simp [CoefficientArray.coeff_one, hh]
  rw [taylorTransportHom_constant_coeff φ Δ 1 hconstant]
  by_cases hg : g = 0 <;> simp [CoefficientArray.coeff_one, hg]

end OrdinaryChartMap

#print axioms length_derivativePartitions
#print axioms ChartGerm.iteratedJet_mul
#print axioms ChartGerm.coordinateDerivative_constant
#print axioms ChartGerm.iteratedJet_constant_mul
#print axioms ChartGerm.iteratedJet_constant
#print axioms OrdinaryChartMap.pullback_constantHom
#print axioms OrdinaryChartMap.taylorJet_constant
#print axioms OrdinaryChartMap.taylorTransportHom_constant_coeff
#print axioms OrdinaryChartMap.taylorTransportHom_one

end Hilbert16.Retest
