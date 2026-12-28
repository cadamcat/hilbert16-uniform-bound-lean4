import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.PacketCalculus.AmbientRateTranslation
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.MonomialFormula
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-!
# Current-factor extraction for a tail monomial

At one retained room, the tail starting at index `j` splits as the current
factor `exp(-γ_j Z_j)` times the strictly later monomial. Both factors use
that room's scales.
Source: 04-calculus.tex:337–346.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}

/-- Coordinates before `j` do not contribute, and the current coordinate
separates from the strictly later sum. -/
theorem tailExponent_sum (γ : Space m) (j : Fin m) (f : Fin m → ℂ) :
    ∑ i, (tailExponent γ j i : ℂ) * f i =
      (γ j : ℂ) * f j + ∑ i : LaterRate j, (γ i.val : ℂ) * f i.val := by
  classical
  have htail : ∀ i, (tailExponent γ j i : ℂ) * f i =
      if i < j then 0 else (γ i : ℂ) * f i := by
    intro i
    by_cases hi : i < j
    · simp [tailExponent, hi]
    · simp [tailExponent, hi]
  simp_rw [htail, Finset.sum_ite, Finset.sum_const_zero, zero_add]
  have hsplit : Finset.univ.filter (fun i => ¬ i < j) =
      insert j (Finset.univ.filter (fun i => j < i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hle
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact (hle hlt).elim
      · exact Or.inl rfl
      · exact Or.inr hgt
    · intro h
      rcases h with rfl | hgt
      · exact lt_irrefl _
      · exact lt_asymm hgt
  rw [hsplit, Finset.sum_insert (by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_irrefl _)]
  have hmem : ∀ i, i ∈ Finset.univ.filter (fun i => j < i) ↔ j < i := by
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hlater :
      ∑ i ∈ Finset.univ.filter (fun i => j < i), (γ i : ℂ) * f i =
        ∑ i : LaterRate j, (γ i.val : ℂ) * f i.val :=
    Finset.sum_subtype (Finset.univ.filter (fun i => j < i)) hmem
      (fun i => (γ i : ℂ) * f i)
  simpa using hlater

/-- The tail monomial extracts its current scale factor exactly. -/
theorem tailMonomial_extract (R : CurrentRoom C sign band) (γ : Space m) (j : Fin m)
    (x : ComplexSpace (n + k)) :
    R.monomialValue (tailExponent γ j) x =
      Complex.exp (-(γ j : ℂ) * R.scaleValue j x) * R.laterMonomialValue j γ x := by
  rw [CurrentRoom.monomialValue, CurrentRoom.laterMonomialValue]
  change Complex.exp (-∑ i, (tailExponent γ j i : ℂ) * R.scaleValue i x) =
    Complex.exp (-(γ j : ℂ) * R.scaleValue j x) *
      Complex.exp (-∑ i : LaterRate j, (γ i.val : ℂ) * R.scaleValue i.val x)
  have hs := tailExponent_sum γ j (fun i => R.scaleValue i x)
  rw [hs, neg_add, Complex.exp_add]
  simp only [neg_mul]

/-- Moving the later monomial into another room multiplies by the exact
rate-difference exponential. Source: 04-calculus.tex:337–350. -/
theorem tailMonomial_translate {sign' : Bool} {band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (γ : Space m) (j : Fin m)
    (x : ComplexSpace (n + k)) :
    R.monomialValue (tailExponent γ j) x =
      Complex.exp (-(γ j : ℂ) * R.scaleValue j x) *
        (S.laterMonomialValue j γ x *
          Complex.exp (R.laterMonomialDifferenceExponent S j γ x)) := by
  rw [tailMonomial_extract, R.later_monomial_translation S j γ x]

/-- The later-room correction has the scalar exponential Taylor remainder.
Source: 04-calculus.tex:337–350. -/
theorem tailMonomial_taylor_remainder {sign' : Bool} {band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (γ : Space m) (j : Fin m) (N : ℕ) (x : ComplexSpace (n + k)) :
    ‖R.monomialValue (tailExponent γ j) x -
        Complex.exp (-(γ j : ℂ) * R.scaleValue j x) *
          S.laterMonomialValue j γ x *
            exponentialTaylor N (R.laterMonomialDifferenceExponent S j γ x)‖ ≤
      ‖Complex.exp (-(γ j : ℂ) * R.scaleValue j x)‖ *
        ‖S.laterMonomialValue j γ x‖ *
          ‖R.laterMonomialDifferenceExponent S j γ x‖ ^ N *
            Real.exp ‖R.laterMonomialDifferenceExponent S j γ x‖ := by
  set a := Complex.exp (-(γ j : ℂ) * R.scaleValue j x)
  set b := S.laterMonomialValue j γ x
  set d := R.laterMonomialDifferenceExponent S j γ x
  have htrans : R.monomialValue (tailExponent γ j) x = a * (b * Complex.exp d) := by
    simpa [a, b, d] using tailMonomial_translate R S γ j x
  have hmul : a * b * exponentialTaylor N d = a * (b * exponentialTaylor N d) := by
    rw [mul_assoc]
  rw [htrans, hmul]
  have hsub : a * (b * Complex.exp d) - a * (b * exponentialTaylor N d) =
      a * (b * (Complex.exp d - exponentialTaylor N d)) := by
    ring
  rw [hsub, norm_mul, norm_mul]
  simpa [mul_assoc] using
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exponentialTaylor_remainder N d) (norm_nonneg b))
      (norm_nonneg a)

end Hilbert16.ExponentialMonomial
