import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
/-! # Uniform bounds for data in a recentered prepared clock -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic argumentCube)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a}

theorem preparedClockPiece_multiplier_bounds (P : ScalarIdentityPiece A)
    {C : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}
    (Q : PreparedFamily C f) (x : Space (a + 2))
    (hx : x ∈ preparedClockRegion P C) :
    0 < |((P.coordinate x).1 - Q.center (fun i => x (Fin.castAdd 2 i))) /
      (P.coordinate x).1| ∧
      |((P.coordinate x).1 - Q.center (fun i => x (Fin.castAdd 2 i))) /
        (P.coordinate x).1| ≤ 1 := by
  have h := PreparedFamily.clock_multiplier_bounds Q (clockBasePoint P x) hx.2
    (by simpa only [clockBasePoint_eq, Fin.snoc_last] using P.positive_clock x hx.1)
  simpa only [clockBasePoint_eq, Fin.snoc_last, Fin.init_snoc] using h

theorem preparedClockPiece_bounded_arguments (P : ScalarIdentityPiece A)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    {f : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C f)
    (x : Space (a + 2)) (hx : x ∈ preparedClockRegion P C) :
    (fun j => Q.argumentCoefficient j (fun k => x (Fin.castAdd 2 k)) *
      Real.rpow ((preparedClockPiece P hC hopen Q).coordinate x).1
        (Q.argumentExponent j : ℝ)) ∈ argumentCube Q.argumentCount := by
  rw [preparedClockPiece_clock P hC hopen Q x hx]
  simpa only [clockBasePoint_eq, Fin.snoc_last, Fin.init_snoc] using
    Q.boundedArguments (clockBasePoint P x) hx.2

theorem preparedClockPiece_pureRepresentative (P : ScalarIdentityPiece A)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    {f : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C f)
    (i : Fin N) (x : Space (a + 2)) (hx : x ∈ preparedClockRegion P C) :
    PreparedFamily.pureRepresentative Q i (clockBasePoint P x) =
      Q.coefficient i (fun k => x (Fin.castAdd 2 k)) *
        Real.rpow ((preparedClockPiece P hC hopen Q).coordinate x).1 (Q.exponent i : ℝ) := by
  rw [preparedClockPiece_clock P hC hopen Q x hx]
  simp only [PreparedFamily.pureRepresentative, clockBasePoint_eq, Fin.snoc_last, Fin.init_snoc]

/-- Every nonnegative datum retains its strong-unit comparisons after
the exact physical clock change. -/
theorem preparedClockPiece_comparison (P : ScalarIdentityPiece A)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    {f : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C f) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i x, x ∈ preparedClockRegion P C →
      0 ≤ f i (clockBasePoint P x) →
      let s := Q.coefficient i (fun k => x (Fin.castAdd 2 k)) *
        Real.rpow ((preparedClockPiece P hC hopen Q).coordinate x).1 (Q.exponent i : ℝ)
      K⁻¹ * s ≤ f i (clockBasePoint P x) ∧ f i (clockBasePoint P x) ≤ K * s := by
  obtain ⟨K, hK, hb⟩ := PreparedFamily.pure_comparison Q
  refine ⟨K, hK, fun i x hx hn => ?_⟩
  have h := hb i (clockBasePoint P x) hx.2 hn
  rw [preparedClockPiece_pureRepresentative P hC hopen Q i x hx] at h
  exact h

#print axioms preparedClockPiece_multiplier_bounds
#print axioms preparedClockPiece_bounded_arguments
#print axioms preparedClockPiece_comparison

end Hilbert16.ScalarSubdivision
