import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.List
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.JetProduct
import Hilbert16.Retest.JetSymmetry
import Hilbert16.Retest.OrdinaryGerm
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorExtraction
/-!
# Finite coordinate contractions in Taylor products

An unnormalized Taylor word contracts actual ambient coordinate jets with
the increment coefficients at its positions. Splitting off the first
coordinate assignment gives a recursive formula. The product rule is the
sum over ordered positional partitions, with repetitions retained.
-/

noncomputable section

open scoped BigOperators

namespace Hilbert16.Retest

universe u v

namespace ChartGerm

variable {Context : Type u} {c : OrdinaryChart Context}

/-- A fixed coordinate derivative passes through any ambient derivative
word in the same chart. -/
theorem iteratedJet_coordinateDerivative (word : List (Fin c.dimension))
    (i : Fin c.dimension) (f : ChartGerm c) :
    iteratedJet word (coordinateDerivative i f) =
      coordinateDerivative i (iteratedJet word f) := by
  have hp : (word ++ [i]).Perm ([i] ++ word) := List.perm_append_comm
  have hj := congrArg (fun H : ChartGerm c →+ ChartGerm c => H f) (iteratedJet_perm hp)
  rw [iteratedJet_append] at hj
  exact hj

end ChartGerm

namespace OrdinaryChartMap

variable {Context : Type u} {c d : OrdinaryChart Context} {n : ℕ}

/-- The finite coordinate contraction before reciprocal-factorial
normalization. Its weights are never differentiated. -/
def unnormalizedTaylorJet (φ : OrdinaryChartMap c d) (Δ : PositiveChartIncrements n c d) :
    List (FlagExponent n) → (ChartGerm d →+ ChartGerm c)
  | [] => φ.pullback.toAddMonoidHom
  | a :: word =>
      { toFun f := ∑ i : Fin d.dimension, (Δ.value i).coeff a *
          unnormalizedTaylorJet φ Δ word (ChartGerm.coordinateDerivativeHom i f)
        map_zero' := by simp
        map_add' f g := by simp only [map_add, mul_add, Finset.sum_add_distrib] }

@[simp]
theorem unnormalizedTaylorJet_nil (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (f : ChartGerm d) :
    φ.unnormalizedTaylorJet Δ [] f = φ.pullback f := rfl

@[simp]
theorem unnormalizedTaylorJet_cons (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (a : FlagExponent n)
    (word : List (FlagExponent n)) (f : ChartGerm d) :
    φ.unnormalizedTaylorJet Δ (a :: word) f =
      ∑ i : Fin d.dimension, (Δ.value i).coeff a *
        φ.unnormalizedTaylorJet Δ word (ChartGerm.coordinateDerivativeHom i f) := rfl

private theorem sum_list_map {α : Type u} {β : Type v} {R : Type*}
    [Fintype α] [AddCommMonoid R] (l : List β) (F : α → β → R) :
    (∑ i, (l.map (F i)).sum) = (l.map (fun p => ∑ i, F i p)).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [Finset.sum_add_distrib, ih]

/-- The unnormalized finite Taylor word has the positional Leibniz sum.
Equal exponent labels keep every positional multiplicity. -/
theorem unnormalizedTaylorJet_mul (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (word : List (FlagExponent n))
    (f g : ChartGerm d) :
    φ.unnormalizedTaylorJet Δ word (f * g) =
      ((derivativePartitions word).map (fun p =>
        φ.unnormalizedTaylorJet Δ p.1 f * φ.unnormalizedTaylorJet Δ p.2 g)).sum := by
  induction word generalizing f g with
  | nil => simp [derivativePartitions]
  | cons a word ih =>
      rw [unnormalizedTaylorJet_cons]
      have hd (i : Fin d.dimension) :
          ChartGerm.coordinateDerivativeHom i (f * g) =
            ChartGerm.coordinateDerivativeHom i f * g +
              f * ChartGerm.coordinateDerivativeHom i g :=
        ChartGerm.coordinateDerivative_mul i f g
      simp only [hd, map_add, ih, mul_add, Finset.sum_add_distrib]
      simp only [derivativePartitions, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, unnormalizedTaylorJet_cons, Finset.sum_mul, Finset.mul_sum]
      simp only [← List.sum_map_mul_left, sum_list_map, mul_assoc]
      simp only [mul_left_comm]

/-- Splitting the coordinate assignments recovers precisely the existing
finite slot sum, with the original ambient derivative convention. -/
theorem unnormalizedTaylorJet_eq_sum (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (word : List (FlagExponent n))
    (f : ChartGerm d) :
    φ.unnormalizedTaylorJet Δ word f =
      ∑ assignment : Fin word.length → Fin d.dimension,
        (∏ i, (Δ.value (assignment i)).coeff (word.get i)) *
          φ.pullback (ChartGerm.iteratedJet (List.ofFn assignment) f) := by
  classical
  induction word generalizing f with
  | nil => simp [ChartGerm.iteratedJet]
  | cons a word ih =>
      rw [unnormalizedTaylorJet_cons]
      simp_rw [ih, Finset.mul_sum]
      calc
        _ = ∑ p : Fin d.dimension × (Fin word.length → Fin d.dimension),
            (Δ.value p.1).coeff a *
              ((∏ i, (Δ.value (p.2 i)).coeff (word.get i)) *
                φ.pullback (ChartGerm.iteratedJet (List.ofFn p.2)
                  (ChartGerm.coordinateDerivativeHom p.1 f))) := by
          rw [Fintype.sum_prod_type]
        _ = _ := by
          apply Fintype.sum_equiv
            (Fin.consEquiv (fun _ : Fin (word.length + 1) => Fin d.dimension))
          intro p
          have hprod :
              (∏ i : Fin (a :: word).length,
                (Δ.value ((Fin.cons p.1 p.2 : Fin (word.length + 1) → Fin d.dimension) i)).coeff
                  ((a :: word).get i)) =
              (Δ.value p.1).coeff a * ∏ i, (Δ.value (p.2 i)).coeff (word.get i) := by
            change (∏ i : Fin (word.length + 1),
              (Δ.value ((Fin.cons p.1 p.2 : Fin (word.length + 1) → Fin d.dimension) i)).coeff
                ((a :: word).get i)) = _
            rw [Fin.prod_univ_succ]
            rfl
          simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_cons, hprod]
          change (Δ.value p.1).coeff a *
            ((∏ i, (Δ.value (p.2 i)).coeff (word.get i)) *
              φ.pullback (ChartGerm.iteratedJet (List.ofFn p.2)
                (ChartGerm.coordinateDerivative p.1 f))) =
            ((Δ.value p.1).coeff a * ∏ i, (Δ.value (p.2 i)).coeff (word.get i)) *
              φ.pullback (ChartGerm.coordinateDerivative p.1
                (ChartGerm.iteratedJet (List.ofFn p.2) f))
          rw [ChartGerm.iteratedJet_coordinateDerivative, mul_assoc]

/-- The normalized Taylor jet is exactly the reciprocal factorial times
the recursive finite coordinate contraction. -/
theorem taylorJet_eq_normalization_mul (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (word : List (FlagExponent n))
    (f : ChartGerm d) :
    φ.taylorJet Δ word f = ChartGerm.taylorNormalization c word.length *
      φ.unnormalizedTaylorJet Δ word f := by
  rw [unnormalizedTaylorJet_eq_sum]
  change (∑ assignment : Fin word.length → Fin d.dimension,
    Δ.slotWeight word assignment *
      φ.pullback (ChartGerm.iteratedJet (List.ofFn assignment) f)) = _
  simp only [PositiveChartIncrements.slotWeight, Finset.mul_sum, mul_assoc]

/-- Real factorial multiplication removes exactly the normalization used
in the existing slot sum. -/
theorem unnormalizedTaylorJet_eq_factorial_mul (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (word : List (FlagExponent n))
    (f : ChartGerm d) :
    φ.unnormalizedTaylorJet Δ word f =
      ChartGerm.constantHom c (word.length.factorial : ℝ) * φ.taylorJet Δ word f := by
  rw [taylorJet_eq_normalization_mul, ← mul_assoc, ChartGerm.taylorNormalization,
    ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    map_one, one_mul]

/-- The normalized product formula includes the exact factorial ratio
for each positional partition, even when exponent labels repeat. -/
theorem taylorJet_mul (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (word : List (FlagExponent n))
    (f g : ChartGerm d) :
    φ.taylorJet Δ word (f * g) =
      ((derivativePartitions word).map (fun p =>
        ChartGerm.constantHom c
          (((p.1.length.factorial : ℝ) * (p.2.length.factorial : ℝ)) /
            (word.length.factorial : ℝ)) *
          (φ.taylorJet Δ p.1 f * φ.taylorJet Δ p.2 g))).sum := by
  rw [taylorJet_eq_normalization_mul, unnormalizedTaylorJet_mul,
    ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [unnormalizedTaylorJet_eq_factorial_mul, unnormalizedTaylorJet_eq_factorial_mul]
  simp only [ChartGerm.taylorNormalization, div_eq_mul_inv, map_mul]
  ac_rfl

end OrdinaryChartMap

#print axioms ChartGerm.iteratedJet_coordinateDerivative
#print axioms OrdinaryChartMap.unnormalizedTaylorJet
#print axioms OrdinaryChartMap.unnormalizedTaylorJet_mul
#print axioms OrdinaryChartMap.unnormalizedTaylorJet_eq_sum
#print axioms OrdinaryChartMap.taylorJet_eq_normalization_mul
#print axioms OrdinaryChartMap.unnormalizedTaylorJet_eq_factorial_mul
#print axioms OrdinaryChartMap.taylorJet_mul

end Hilbert16.Retest
