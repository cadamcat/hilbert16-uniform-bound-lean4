import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedZeroPatterns
import Hilbert16.ScalarSubdivision.RationalPrefactorField
import Hilbert16.ScalarSubdivision.SignedClock
/-! # Exact leading amplitude and Euler clock factors after preparation -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

/-- The physical clock change retains its signed new-clock/old-clock
multiplier exactly. Source: 09-subdivision.tex:78–105. -/
theorem preparedClockPiece_scalar_multiplier {d a N : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    {data : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C data)
    (x : Space (a + 2)) :
    let p := fun k => x (Fin.castAdd 2 k)
    let T := preparedClockPiece P hC hopen Q
    T.scalar p (T.coordinate x) =
      Q.side * (T.coordinate x).1 / (P.coordinate x).1 * P.scalar p (P.coordinate x) := by
  let p : Space a := fun k => x (Fin.castAdd 2 k)
  let T := preparedClockPiece P hC hopen Q
  have h := clockChangePiece_scalar P Q.center Q.sideSign (preparedClockDomain P hC hopen Q)
    p (P.coordinate x)
  have hclock : Q.side * (T.coordinate x).1 = (P.coordinate x).1 - Q.center p := by
    change Q.side * (Q.side * ((P.coordinate x).1 - Q.center p)) = _
    rcases Q.sideSign with hs | hs <;> rw [hs] <;> ring
  change T.scalar p (T.coordinate x) = _
  rw [hclock]
  exact h

/-- The new Euler clock contributes one to the exact rational leading
time exponent. Both the denominator and old-clock units remain in the
independent analytic factor. Source: 09-subdivision.tex:78–105,233–254. -/
theorem prepared_rational_clock_factorization {τ : ℝ} (hτ : 0 < τ)
    (σ a b c U V W oldClock lead denominator u correction : ℝ)
    (α β γ : ℚ) (m : ℤ)
    (hLead : lead = a * Real.rpow τ (α : ℝ) * U)
    (hDen : denominator = b * Real.rpow τ (β : ℝ) * V)
    (hOld : oldClock = c * Real.rpow τ (γ : ℝ) * W) :
    σ * τ / oldClock * (lead / denominator) * u ^ m * correction =
      (σ * a / b / c) * Real.rpow τ ((1 + α - β - γ : ℚ) : ℝ) * u ^ m *
        (U / V / W * correction) := by
  rw [hLead, hDen, hOld]
  simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_one, Real.rpow_eq_pow, Real.rpow_sub hτ,
    Real.rpow_add hτ, Real.rpow_one, div_eq_mul_inv, mul_inv_rev]
  ring

theorem PreparedFamily.leading_amplitude_nonzero {a N : ℕ} {C : Set (Space (a + 1))}
    {data : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C data)
    (lead denominator oldClock : Fin N) (z : Space (a + 1)) (hz : z ∈ C)
    (hLead : data lead z ≠ 0) (hDen : data denominator z ≠ 0)
    (hOld : data oldClock z ≠ 0) :
    Q.side * Q.coefficient lead (Fin.init z) / Q.coefficient denominator (Fin.init z) /
      Q.coefficient oldClock (Fin.init z) ≠ 0 := by
  have hside : Q.side ≠ 0 := by rcases Q.sideSign with hs | hs <;> rw [hs] <;> norm_num
  have hcoeff (k : Fin N) (hk : data k z ≠ 0) : Q.coefficient k (Fin.init z) ≠ 0 :=
    mt (PreparedFamily.datum_zero_iff Q k z hz).mpr hk
  exact div_ne_zero (div_ne_zero (mul_ne_zero hside (hcoeff lead hLead))
    (hcoeff denominator hDen)) (hcoeff oldClock hOld)

#print axioms preparedClockPiece_scalar_multiplier
#print axioms prepared_rational_clock_factorization
#print axioms PreparedFamily.leading_amplitude_nonzero

end Hilbert16.ScalarSubdivision
