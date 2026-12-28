import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Prefixes of product arrays

Source: 04-calculus.tex:245–268.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {m n : ℕ} {b : Space n}

/-- Exponent coordinates are additive. -/
private theorem exponentCoordinates_add (m : ℕ) :
    ∀ x y : Retest.FlagExponent m,
      exponentCoordinates m (x + y) = exponentCoordinates m x + exponentCoordinates m y := by
  induction m with
  | zero =>
    intro _ _
    funext i
    exact i.elim0
  | succ m ih =>
    intro x y
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrFun (ih (ofLex x).2 (ofLex y).2) j

/- Proof sketch. Pass to `toHahnSeries` (`Retest.toHahnSeries_mul`): a nonzero coefficient
of a product is at a sum `ν₁ + ν₂` of exponents with nonzero coefficients
(`HahnSeries.mul_coeff`, a nonzero finite sum has a nonzero term); the coordinates are
additive (`exponentCoordinates` of a sum, as in `exponentOfCoordinates_add`), so the
first `p` coordinates are `π + π'`. -/
/-- The product of arrays under the prefixes `π` and `π'` lies under `π + π'`.
Source: 04-calculus.tex:245–268. -/
theorem productArray_prefix {p : Fin m} {π π' : Space p.val} (A₁ A₂ : PairedArray m n b)
    (h₁ : ∀ sign ν, (A₁ sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩)
    (h₂ : ∀ sign ν, (A₂ sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π' ⟨j.val, hj⟩) :
    ∀ sign ν, ((A₁ * A₂) sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = (π + π') ⟨j.val, hj⟩ := by
  intro sign ν hν j hj
  have hcoeff :
      ((A₁ sign).toHahnSeries * (A₂ sign).toHahnSeries).coeff ν ≠ 0 := by
    rw [← Retest.CoefficientArray.toHahnSeries_mul]
    exact hν
  obtain ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩ :=
    HahnSeries.support_mul_subset (Function.mem_support.mpr hcoeff)
  have hsum := congrFun (exponentCoordinates_add m ν₁ ν₂) j
  rw [hsum, Pi.add_apply, h₁ sign ν₁ hν₁ j hj, h₂ sign ν₂ hν₂ j hj]
  exact (Pi.add_apply π π' ⟨j.val, hj⟩).symm

end Hilbert16.OwningSymbols
