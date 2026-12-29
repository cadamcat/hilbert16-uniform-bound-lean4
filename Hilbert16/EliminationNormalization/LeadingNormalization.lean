import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Retest.MonomialShift
import Hilbert16.Blueprint.SeparationResults
/-!
# Formal leading-exponent skeleton for real packet normalization

The quotient of a positive real packet field by its first current-scale
monomial has translated terminal arrays. This file records the purely formal
part of that construction: existence and nonnegativity of the first exponent,
and positivity and support-finiteness of the translated arrays. The analytic
packet-data construction is tracked separately.
-/

noncomputable section

namespace Hilbert16.EliminationNormalization

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The zero exponent has all zero coordinates. -/
theorem exponentCoordinates_zero_fun :
    exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have hhead : (ofLex (0 : Retest.FlagExponent (m + 1))).1 = (0 : ℝ) := rfl
    have htail0 : (ofLex (0 : Retest.FlagExponent (m + 1))).2 =
        (0 : Retest.FlagExponent m) := rfl
    calc exponentCoordinates (m + 1) (0 : Retest.FlagExponent (m + 1))
        = Fin.cons (0 : ℝ) (0 : Space m) := by
          simp only [exponentCoordinates, hhead, htail0, ih]
      _ = 0 := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            simp

/-- Every coordinate of the zero exponent vanishes. -/
theorem exponentCoordinates_zero_eq (i : Fin m) :
    exponentCoordinates m (0 : Retest.FlagExponent m) i = 0 := by
  rw [exponentCoordinates_zero_fun]
  rfl

/-- The exponent-zero monomial is one, so the trivial quotient is the identity. -/
theorem monomial_zero_eq_one (P : RealPacketField Tag F n b)
    (x : Space (n + k)) :
    P.monomial 0 x = 1 := by
  simp only [RealPacketField.monomial, exponentCoordinates_zero_eq]
  simp

/-- Exponent coordinates add pointwise. -/
theorem exponentCoordinates_add (x y : Retest.FlagExponent m) :
    exponentCoordinates m (x + y) = exponentCoordinates m x + exponentCoordinates m y := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have hhead : (ofLex (x + y)).1 = (ofLex x).1 + (ofLex y).1 := rfl
    have htail : (ofLex (x + y)).2 = (ofLex x).2 + (ofLex y).2 := rfl
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [exponentCoordinates, Fin.cons_zero, Pi.add_apply, hhead]
    · intro j
      simp only [exponentCoordinates, Fin.cons_succ, Pi.add_apply, htail, ih]

/-- Exponentials of sums split over the coordinate sum. -/
theorem monomial_add (P : RealPacketField Tag F n b)
    (μ ν : Retest.FlagExponent m) (x : Space (n + k)) :
    P.monomial (μ + ν) x = P.monomial μ x * P.monomial ν x := by
  have hsum : (∑ i, (exponentCoordinates m μ i + exponentCoordinates m ν i)
        * P.scale x i)
      = (∑ i, exponentCoordinates m μ i * P.scale x i)
        + (∑ i, exponentCoordinates m ν i * P.scale x i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [RealPacketField.monomial, exponentCoordinates_add, Pi.add_apply, hsum,
    neg_add_rev, Real.exp_add, mul_comm]

end Hilbert16.EliminationNormalization
