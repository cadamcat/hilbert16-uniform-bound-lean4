import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedInverseClockDomains
import Hilbert16.ScalarSubdivision.RationalClockCoefficientDefinability
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalDiskTransforms
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ReclockedRationalData
/-! # Exact rational disks on prepared physical clock cells -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily)

variable {d a M q N : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {C : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}

def RationalScalarData.preparedClock (R : RationalScalarData P M q)
    (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C f) : RationalScalarData (preparedClockPiece P hC hopen Q) M q :=
  R.clockChange Q.center Q.sideSign (preparedClockDomain P hC hopen Q)

/-- Exact old coefficients are composed with the inverse prepared clock;
the numerator also retains the full signed Euler-clock ratio.
Source: 09-subdivision.tex:78–105,466–470. -/
theorem RationalScalarData.preparedClock_polynomials (R : RationalScalarData P M q)
    (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C f) (v : Space (a + 1)) :
    (R.preparedClock hC hopen Q).numerator v =
        Polynomial.C (Q.side * v (Fin.last a) /
          (Q.center (Fin.init v) + Q.side * v (Fin.last a))) *
          R.numerator (previousClockBase Q.center Q.side v) ∧
      (R.preparedClock hC hopen Q).denominator v =
        R.denominator (previousClockBase Q.center Q.side v) := ⟨rfl, rfl⟩

theorem RationalScalarData.preparedClock_definable (R : RationalScalarData P M q)
    (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C f) (hR : R.DefinableOn C) :
    (R.preparedClock hC hopen Q).DefinableOn (previousClockBase Q.center Q.side ⁻¹' C) :=
  R.clockChange_definable Q.center Q.sideSign (preparedClockDomain P hC hopen Q)
    (PreparedFamily.previousClockBase_preimage_definable Q hC) hR
    (PreparedFamily.previousClockBase_center_definable Q hC) (fun _ hv => hv)

/-- Restrict the coefficient base to the prepared cell before pulling it
back. The physical state and its larger pole-free disk are unchanged.
Source: 09-subdivision.tex:384–401,466–470. -/
def RationalDiskData.preparedClock {R : RationalScalarData P M q} {ρ : ℝ}
    (D : RationalDiskData R ρ) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C f) (hsub : C ⊆ D.base) :
    RationalDiskData (R.preparedClock hC hopen Q) ρ where
  base := previousClockBase Q.center Q.side ⁻¹' C
  base_definable := PreparedFamily.previousClockBase_preimage_definable Q hC
  base_actual x hx := by
    change previousClockBase Q.center Q.side
      (clockBasePoint (clockChangePiece P Q.center Q.sideSign
        (preparedClockDomain P hC hopen Q)) x) ∈ C
    rw [previousClockBase_actual]
    exact hx.2
  radius_positive := D.radius_positive
  state_small x hx := D.state_small x hx.1
  denominator_regular v hv := D.denominator_regular _ (hsub hv)

theorem RationalDiskData.preparedClock_base {R : RationalScalarData P M q} {ρ : ℝ}
    (D : RationalDiskData R ρ) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C f) (hsub : C ⊆ D.base) :
    (D.preparedClock hC hopen Q hsub).base = previousClockBase Q.center Q.side ⁻¹' C := rfl

theorem preparedClockPiece_state (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C f) (x : Space (a + 2)) :
    ((preparedClockPiece P hC hopen Q).coordinate x).2 = (P.coordinate x).2 := rfl

#print axioms RationalScalarData.preparedClock
#print axioms RationalScalarData.preparedClock_polynomials
#print axioms RationalScalarData.preparedClock_definable
#print axioms RationalDiskData.preparedClock
#print axioms RationalDiskData.preparedClock_base
#print axioms preparedClockPiece_state

end Hilbert16.ScalarSubdivision
