import Hilbert16.Retest.ArrayDerivation
/-!
# Triangular logarithmic rates and derivative support

A logarithmic-rate exponent has zero coordinates before its owning slot
and a nonnegative coordinate at that slot. Later coordinates are unrestricted.
Its product with an Euler contribution preserves strict positivity, because
the Euler weight kills every term whose owning coordinate is zero. The full
ambient symbolic derivative therefore preserves both nonnegative and
strict-positive support.
-/

noncomputable section

open scoped BigOperators Pointwise

namespace Hilbert16.Retest

universe u v

variable {n k : ℕ} {R : Type u}

namespace FlagExponent

/-- Zero earlier coordinates and a nonnegative owning coordinate, with
no condition on the later coordinates of a logarithmic-rate exponent. -/
def LogRateExponent : {n : ℕ} → Fin n → FlagExponent n → Prop
  | 0, i, _ => Fin.elim0 i
  | _ + 1, i, g => Fin.cases (0 ≤ (ofLex g).1)
      (fun j => (ofLex g).1 = 0 ∧ LogRateExponent j (ofLex g).2) i

@[simp]
theorem logRateExponent_zero (g : FlagExponent (n + 1)) :
    LogRateExponent (0 : Fin (n + 1)) g ↔ 0 ≤ (ofLex g).1 := Iff.rfl

@[simp]
theorem logRateExponent_succ (i : Fin n) (g : FlagExponent (n + 1)) :
    LogRateExponent i.succ g ↔ (ofLex g).1 = 0 ∧ LogRateExponent i (ofLex g).2 := Iff.rfl

/-- A triangular rate exponent cannot erase the first positive coordinate
of a source term with nonzero owning-coordinate Euler weight. -/
theorem add_pos_of_logRateExponent (i : Fin n) {a b : FlagExponent n}
    (ha : 0 < a) (hi : coordinateHom i a ≠ 0) (hb : LogRateExponent i b) :
    0 < a + b := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      have hlex : (0 : ℝ) < (ofLex a).1 ∨
          (0 : ℝ) = (ofLex a).1 ∧ (0 : FlagExponent n) < (ofLex a).2 :=
        Prod.Lex.lt_iff.mp ha
      apply Prod.Lex.lt_iff.mpr
      change (0 : ℝ) < (ofLex a).1 + (ofLex b).1 ∨
        (0 : ℝ) = (ofLex a).1 + (ofLex b).1 ∧
          (0 : FlagExponent n) < (ofLex a).2 + (ofLex b).2
      cases i using Fin.cases with
      | zero =>
          change (ofLex a).1 ≠ 0 at hi
          change 0 ≤ (ofLex b).1 at hb
          have hhead : 0 < (ofLex a).1 := by
            rcases hlex with hhead | ⟨hhead, _⟩
            · exact hhead
            · exact False.elim (hi hhead.symm)
          exact Or.inl (add_pos_of_pos_of_nonneg hhead hb)
      | succ i =>
          change coordinateHom i (ofLex a).2 ≠ 0 at hi
          change (ofLex b).1 = 0 ∧ LogRateExponent i (ofLex b).2 at hb
          rcases hlex with hhead | ⟨hhead, htail⟩
          · apply Or.inl
            simpa only [hb.1, add_zero] using hhead
          · refine Or.inr ⟨?_, ih i htail hi hb.2⟩
            rw [← hhead, hb.1, add_zero]

end FlagExponent

namespace CoefficientArray

variable [CommRing R]

/-- Finite array sums are finite sums on every ordinary coefficient. -/
@[simp]
theorem coeff_sum {ι : Type v} (s : Finset ι) (a : ι → CoefficientArray n R)
    (g : FlagExponent n) : (∑ i ∈ s, a i).coeff g = ∑ i ∈ s, (a i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih => simp only [Finset.sum_insert hi, coeff_add, Pi.add_apply, ih]

/-- Every surviving rate/Euler contribution from a nonnegative source
array has strictly positive exponent, including when the rate has negative
later coordinates. The real coefficient map need not be injective. -/
theorem support_rate_euler_positive (ρ : ℝ →+* R) (i : Fin n)
    (rate a : CoefficientArray n R)
    (hrate : ∀ g ∈ Function.support rate.coeff, FlagExponent.LogRateExponent i g)
    (ha : ∀ g ∈ Function.support a.coeff, 0 ≤ g) :
    ∀ g ∈ Function.support
      (rate * eulerHom (ρ.toAddMonoidHom.comp (FlagExponent.coordinateHom i)) a).coeff,
      0 < g := by
  intro g hg
  rcases support_mul_subset rate _ hg with ⟨γ, hγ, raw, hraw, hsum⟩
  have hsource : raw ∈ Function.support a.coeff := support_eulerHom_subset _ a hraw
  have hcoordinate : FlagExponent.coordinateHom i raw ≠ 0 := by
    intro hz
    exact hraw (by simp [hz])
  have hrawne : raw ≠ 0 := by
    intro hz
    exact hcoordinate (by simp [hz])
  have hrawpos : 0 < raw := lt_of_le_of_ne (ha raw hsource) (Ne.symm hrawne)
  change γ + raw = g at hsum
  rw [← hsum, add_comm]
  exact FlagExponent.add_pos_of_logRateExponent i hrawpos hcoordinate (hrate γ hγ)

end CoefficientArray

variable {Context : Type v}

namespace TaggedDerivative

end TaggedDerivative

namespace ChartGerm

variable {c : OrdinaryChart Context}

end ChartGerm

end Hilbert16.Retest
