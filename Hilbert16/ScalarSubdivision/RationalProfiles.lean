import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.NormalizedNumerator
import Hilbert16.ScalarSubdivision.PoleExtraction
/-! # Rational profiles for the exact numerator and pole ratios -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

def rationalProfileValue (b : ℝ) (α β : ℚ) (τ u : ℝ) : ℝ :=
  b * Real.rpow τ (α : ℝ) * Real.rpow u (β : ℝ)

theorem numeratorRatio_prepared {N : ℕ} (b U : Fin (N + 1) → ℝ)
    (α : Fin (N + 1) → ℚ) (r l : Fin (N + 1)) {τ u : ℝ}
    (hτ : 0 < τ) :
    numeratorRatio (fun k => b k * Real.rpow τ (α k : ℝ) * U k) r l u =
      rationalProfileValue (b l / b r) (α l - α r) ((l.val : ℚ) - r.val) τ u *
        (U l / U r) := by
  have hs : (((l.val : ℚ) - r.val : ℚ) : ℝ) = (((l.val : ℤ) - r.val : ℤ) : ℝ) := by
    push_cast
    rfl
  simp only [numeratorRatio, rationalProfileValue, hs, Rat.cast_sub, Real.rpow_eq_pow,
    Real.rpow_sub hτ, Real.rpow_intCast]
  ring

def nonleadingIndex {N : ℕ} (r : Fin (N + 1))
    (k : Fin (Finset.univ.erase r).card) : Fin (N + 1) :=
  (((Finset.univ.erase r).equivFin).symm k).val

theorem nonleadingIndex_ne {N : ℕ} (r : Fin (N + 1))
    (k : Fin (Finset.univ.erase r).card) : nonleadingIndex r k ≠ r :=
  (Finset.mem_erase.mp (((Finset.univ.erase r).equivFin).symm k).property).1

/-- Every nonleading numerator term gives a nonconstant profile, even
when the clock powers coincide. Source: 09-subdivision.tex:213–242. -/
def numeratorProfiles {a N : ℕ} (b : Fin (N + 1) → Space a → ℝ)
    (α : Fin (N + 1) → ℚ) (r : Fin (N + 1)) : ScalarProfiles a where
  count := (Finset.univ.erase r).card
  coefficient k p := b (nonleadingIndex r k) p / b r p
  clockPower k := α (nonleadingIndex r k) - α r
  statePower k := ((nonleadingIndex r k).val : ℚ) - r.val
  nonconstant k := by
    right
    intro h
    apply nonleadingIndex_ne r k
    apply Fin.ext
    exact_mod_cast sub_eq_zero.mp h

theorem numeratorProfiles_count {a N : ℕ} (b : Fin (N + 1) → Space a → ℝ)
    (α : Fin (N + 1) → ℚ) (r : Fin (N + 1)) :
    (numeratorProfiles b α r).count = N := by
  simp [numeratorProfiles]

theorem numeratorProfiles_ratio {a N : ℕ} (b : Fin (N + 1) → Space a → ℝ)
    (α : Fin (N + 1) → ℚ) (r : Fin (N + 1)) (p : Space a)
    (U : Fin (N + 1) → ℝ) {τ u : ℝ} (hτ : 0 < τ)
    (k : Fin (numeratorProfiles b α r).count) :
    numeratorRatio (fun l => b l p * Real.rpow τ (α l : ℝ) * U l)
        r (nonleadingIndex r k) u =
      (numeratorProfiles b α r).value p τ u k * (U (nonleadingIndex r k) / U r) :=
  numeratorRatio_prepared (fun l => b l p) U α r (nonleadingIndex r k) hτ

def poleProfileValue (C : ℝ) (γ : ℚ) (large : Bool) (τ u : ℝ) : ℝ :=
  if large then rationalProfileValue C γ (-1) τ u
    else rationalProfileValue C⁻¹ (-γ) 1 τ u

theorem poleProfileValue_large (C : ℝ) (γ : ℚ) (τ u : ℝ) :
    poleProfileValue C γ true τ u = C * Real.rpow τ (γ : ℝ) / u := by
  simp only [poleProfileValue, Bool.true_eq, ↓reduceIte, rationalProfileValue,
    Rat.cast_neg, Rat.cast_one, Real.rpow_eq_pow, Real.rpow_neg_one]
  rfl

theorem poleProfileValue_small (C : ℝ) (γ : ℚ) {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    poleProfileValue C γ false τ u = u / (C * Real.rpow τ (γ : ℝ)) := by
  simp [poleProfileValue, rationalProfileValue, Real.rpow_eq_pow,
    Real.rpow_neg hτ.le, div_eq_mul_inv]
  ring

/-- Pole profiles always have state power one or minus one. Dormant
zero displacements are retained as zero large-state profiles.
Source: 09-subdivision.tex:213–242. -/
def poleProfiles {a q : ℕ} (C : Fin q → Space a → ℝ) (γ : Fin q → ℚ)
    (large : Fin q → Bool) : ScalarProfiles a where
  count := q
  coefficient k p := if large k then C k p else (C k p)⁻¹
  clockPower k := if large k then γ k else -γ k
  statePower k := if large k then -1 else 1
  nonconstant k := by
    right
    cases h : large k <;> simp [h]

theorem poleProfiles_value {a q : ℕ} (C : Fin q → Space a → ℝ) (γ : Fin q → ℚ)
    (large : Fin q → Bool) (p : Space a) (τ u : ℝ) (k : Fin q) :
    (poleProfiles C γ large).value p τ u k = poleProfileValue (C k p) (γ k) (large k) τ u := by
  cases h : large k <;> simp [poleProfiles, ScalarProfiles.value, poleProfileValue,
    rationalProfileValue, h]

#print axioms numeratorRatio_prepared
#print axioms numeratorProfiles_ratio
#print axioms poleProfiles

end Hilbert16.ScalarSubdivision
