import Hilbert16.ScalarSubdivision.ContactProfiles
/-! # Fixed finite blocks for ordinary and pure-time arguments -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def ordinaryPureData {a n : ℕ} (b : Fin n → Space a → ℝ) (r : Fin n → ℚ)
    (p : Space a) : Space n := fun j => if r j = 0 then b j p else 0

/-- Slots with zero time exponent remain ordinary arguments. Their
unused profile slots have zero coefficient and a nonzero fixed exponent.
Source: 09-subdivision.tex:115–146,233–254. -/
def pureTimeProfiles {a n : ℕ} (b : Fin n → Space a → ℝ) (r : Fin n → ℚ) : ScalarProfiles a where
  count := n
  coefficient j p := if r j = 0 then 0 else b j p
  clockPower j := if r j = 0 then 1 else r j
  statePower _ := 0
  nonconstant j := by
    left
    by_cases h : r j = 0 <;> simp [h]

def reconstructPureArguments {K : Type*} {n : ℕ} (r : Fin n → ℚ)
    (y X : Fin n → K) : Fin n → K := fun j => if r j = 0 then y j else X j

/-- Select ordinary or profile coordinates in the first block, and
retain the complete mixed-profile block. The dimensions do not depend
on which exponents vanish. Source: 09-subdivision.tex:233–254. -/
def splitArgumentMap {K : Type*} {n m : ℕ} (r : Fin n → ℚ)
    (z : Fin (n + (n + m)) → K) : Fin (n + m) → K :=
  Fin.append (reconstructPureArguments r (fun j => z (Fin.castAdd (n + m) j))
    (fun j => z (Fin.natAdd n (Fin.castAdd m j))))
    (fun j => z (Fin.natAdd n (Fin.natAdd n j)))

theorem splitArgumentMap_zero {K : Type*} [Zero K] {n m : ℕ} (r : Fin n → ℚ)
    (y : Fin n → K) :
    splitArgumentMap r (Fin.append y (0 : Fin (n + m) → K)) =
      Fin.append (fun j => if r j = 0 then y j else 0) (0 : Fin m → K) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [splitArgumentMap, reconstructPureArguments, Fin.append_left, Fin.append_right, Pi.zero_apply]
  · simp only [splitArgumentMap, Fin.append_right, Pi.zero_apply]

theorem pureTimeProfiles_small {a n : ℕ} (b : Fin n → Space a → ℝ) (r : Fin n → ℚ)
    (p : Space a) (τ u : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ j, r j ≠ 0 → |b j p * Real.rpow τ (r j : ℝ)| < δ) :
    ‖(pureTimeProfiles b r).value p τ u‖ < δ := by
  apply (pi_norm_lt_iff hδ).mpr
  intro j
  by_cases h : r j = 0
  · simpa [pureTimeProfiles, ScalarProfiles.value, h] using hδ
  · simpa [pureTimeProfiles, ScalarProfiles.value, h, Real.norm_eq_abs] using hsmall j h

end Hilbert16.ScalarSubdivision
