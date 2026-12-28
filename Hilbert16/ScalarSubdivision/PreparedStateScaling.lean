import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.ShiftedPureStateScaling
import Hilbert16.ScalarSubdivision.StateScaling
/-! # Physical state charts for pure representatives on prepared cells -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily parameterBase)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a}
  {C : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}

theorem preparedClockCoefficient_definable (P : ScalarIdentityPiece A)
    (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C f) (i : Fin N) :
    GloballySubanalyticOn (preparedClockRegion P C)
      (fun x => Q.coefficient i (fun j => x (Fin.castAdd 2 j))) := by
  have h := globallySubanalyticOn_polynomial_preimage (Q.coefficientDefinable i)
    (fun j => MvPolynomial.X (Fin.castAdd 2 j))
  simp only [MvPolynomial.eval_X] at h
  apply globallySubanalyticOn_mono h (preparedClockDomain P hC hopen Q).definable
  intro x hx
  exact ⟨(P.coordinate x).1, by simpa only [clockBasePoint_eq] using hx.2⟩

def preparedStateScalingDomain (P : ScalarIdentityPiece A)
    (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase C, Q.coefficient i p ≠ 0) :
    StateScalingDomain P (PreparedFamily.clockScale Q i) :=
  shiftedPureStateScalingDomain (Q.coefficient i) Q.center Q.sideSign (Q.exponent i)
    (preparedClockDomain P hC hopen Q) (preparedClockCoefficient_definable P hC hopen Q i)
    (fun x hx => hne _ ⟨(P.coordinate x).1,
      by simpa only [clockBasePoint_eq] using hx.2⟩)

/-- The physical region is exactly the prepared clock cell. The scale
is its actual pure representative, before changing the Euler clock.
Source: 09-subdivision.tex:461–493. -/
def preparedStatePiece (P : ScalarIdentityPiece A)
    (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase C, Q.coefficient i p ≠ 0) : ScalarIdentityPiece A :=
  shiftedPureStatePiece (Q.coefficient i) Q.center Q.sideSign (Q.exponent i)
    (preparedClockDomain P hC hopen Q) (preparedClockCoefficient_definable P hC hopen Q i)
    (fun x hx => hne _ ⟨(P.coordinate x).1,
      by simpa only [clockBasePoint_eq] using hx.2⟩)

theorem preparedStatePiece_coordinate (P : ScalarIdentityPiece A)
    (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase C, Q.coefficient i p ≠ 0)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) :
    (preparedStatePiece P hC hopen Q i hne).coordinate x =
      (((preparedClockPiece P hC hopen Q).coordinate x).1,
        (P.coordinate x).2 / PreparedFamily.pureRepresentative Q i (clockBasePoint P x)) := by
  rw [PreparedFamily.pureRepresentative_eq_clockScale Q i hx.2]
  simp only [clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last]
  rfl

/-- The full scalar identity includes both the Euler multiplier and
the exact rational scale drift. Source: 09-subdivision.tex:479–493. -/
theorem preparedStatePiece_scalar_actual (P : ScalarIdentityPiece A)
    (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase C, Q.coefficient i p ≠ 0)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let R := preparedStatePiece P hC hopen Q i hne
    R.scalar p (R.coordinate x) =
      (((P.coordinate x).1 - Q.center p) / (P.coordinate x).1) *
        P.scalar p (P.coordinate x) / PreparedFamily.pureRepresentative Q i (clockBasePoint P x) -
          (Q.exponent i : ℝ) * (R.coordinate x).2 := by
  dsimp only
  rw [preparedClockPiece_pureRepresentative P hC hopen Q i x hx]
  exact shiftedPureStatePiece_scalar_actual _ _ _ _ _ _ _ hx

#print axioms preparedClockCoefficient_definable
#print axioms preparedStateScalingDomain
#print axioms preparedStatePiece
#print axioms preparedStatePiece_coordinate
#print axioms preparedStatePiece_scalar_actual

end Hilbert16.ScalarSubdivision
