import Mathlib.Algebra.BigOperators.Fin
import Hilbert16.ScalarSubdivision.PoleGeometry
/-! # Exact extraction of far pole factors with multiplicities -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open scoped BigOperators

def poleRatio (pole : ℂ) (large : Bool) (u : ℂ) : ℂ :=
  if large then pole / u else u / pole

def poleBaseFactor (pole : ℂ) (large : Bool) : ℂ :=
  if large then 1 else -pole

def poleStateExponent (large : Bool) : ℕ := if large then 1 else 0

theorem pole_extraction (pole u : ℂ) (large : Bool) (hu : u ≠ 0)
    (hp : large = false → pole ≠ 0) :
    u - pole = poleBaseFactor pole large * u ^ poleStateExponent large *
      (1 - poleRatio pole large u) := by
  cases large with
  | false => simpa [poleBaseFactor, poleStateExponent, poleRatio] using pole_factor_small u pole (hp rfl)
  | true => simpa [poleBaseFactor, poleStateExponent, poleRatio] using pole_factor_large u pole hu

variable {q : ℕ}

def poleAmplitude (poles : Fin q → ℂ) (large : Fin q → Bool) : ℂ :=
  ∏ k, poleBaseFactor (poles k) (large k)

def poleStatePower (large : Fin q → Bool) : ℕ := ∑ k, poleStateExponent (large k)

def poleCorrectionProduct (poles : Fin q → ℂ) (large : Fin q → Bool) (u : ℂ) : ℂ :=
  ∏ k, (1 - poleRatio (poles k) (large k) u)

def poleReciprocalUnit (poles : Fin q → ℂ) (large : Fin q → Bool) (u : ℂ) : ℂ :=
  ∏ k, (1 - poleRatio (poles k) (large k) u)⁻¹

theorem poleStatePower_le (large : Fin q → Bool) : poleStatePower large ≤ q := by
  calc
    poleStatePower large ≤ ∑ _k : Fin q, 1 := by
      apply Finset.sum_le_sum
      intro k _
      cases large k <;> simp [poleStateExponent]
    _ = q := by simp

theorem poleAmplitude_ne_zero (poles : Fin q → ℂ) (large : Fin q → Bool)
    (hp : ∀ k, large k = false → poles k ≠ 0) : poleAmplitude poles large ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  cases h : large k
  · simpa only [poleBaseFactor, h, Bool.false_eq_true, ↓reduceIte, neg_ne_zero] using hp k h
  · simp [poleBaseFactor, h]

/-- Every repeated pole contributes its own exact factor. A zero
displacement on a large-state branch contributes one power of state.
Source: 09-subdivision.tex:223–233. -/
theorem poleProduct_factorization (poles : Fin q → ℂ) (large : Fin q → Bool)
    {u : ℂ} (hu : u ≠ 0) (hp : ∀ k, large k = false → poles k ≠ 0) :
    (∏ k, (u - poles k)) = poleAmplitude poles large * u ^ poleStatePower large *
      poleCorrectionProduct poles large u := by
  simp_rw [pole_extraction _ u _ hu (hp _)]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rfl

theorem poleReciprocalUnit_eq_inv (poles : Fin q → ℂ) (large : Fin q → Bool) (u : ℂ) :
    poleReciprocalUnit poles large u = (poleCorrectionProduct poles large u)⁻¹ := by
  simp [poleReciprocalUnit, poleCorrectionProduct]

theorem poleProduct_inv_factorization (poles : Fin q → ℂ) (large : Fin q → Bool)
    {u : ℂ} (hu : u ≠ 0) (hp : ∀ k, large k = false → poles k ≠ 0) :
    (∏ k, (u - poles k))⁻¹ =
      (poleAmplitude poles large)⁻¹ * u ^ (-(poleStatePower large : ℤ)) *
        poleReciprocalUnit poles large u := by
  rw [poleProduct_factorization poles large hu hp, mul_inv, mul_inv,
    zpow_neg, zpow_natCast, poleReciprocalUnit_eq_inv]

theorem zero_pole_extraction (u : ℂ) :
    poleBaseFactor 0 true * u ^ poleStateExponent true * (1 - poleRatio 0 true u) = u := by
  simp [poleBaseFactor, poleStateExponent, poleRatio]

#print axioms poleProduct_factorization
#print axioms poleProduct_inv_factorization
#print axioms poleAmplitude_ne_zero

end Hilbert16.ScalarSubdivision
