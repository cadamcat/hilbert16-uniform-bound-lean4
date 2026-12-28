import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.PreparedClock
/-! # Prepared clocks do not increase the state derivative

Proof sketch:
1. `preparedClockPiece P hC hopen Q = clockChangePiece P Q.center Q.sideSign _`; its coordinate
   is `signedClock (Q.center p) Q.side (P.coordinate x)`, so the state is unchanged
   (`Prod.snd` of `signedClock` is the old state).
2. Its scalar is `clockChangeScalar`: `σ q.1 / t * P.scalar p (t, q.2)` with
   `t = (signedClockInverse (Q.center p) σ q).1 = Q.center p + σ q.1`; at the new clock value
   `q.1 = σ (τ - Q.center p)` this gives `t = τ`. So the `u`-derivative is the old one times
   `σ q.1 / τ = (τ - Q.center p) / τ` up to sign.
3. `PreparedFamily.clock_multiplier_bounds` (PreparedClock.lean:30) gives `|(τ - c)/τ| ≤ 1` on the
   cell (`clockBasePoint P x ∈ C` from the region); conclude by `abs_mul` and `mul_le_of_le_one_left`.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set
open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A prepared clock piece keeps the state, and its scalar is the old scalar
times an Euler multiplier of modulus at most one: its state derivative is at
most the old one. Source: 09-subdivision.tex:78–105. -/
theorem preparedClockPiece_state_deriv_le (P : ScalarIdentityPiece A)
    {C : Set (Space (a + 1))} (hC : Preparation.GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C}) {N : ℕ}
    {f : Fin N → Space (a + 1) → ℝ} (Q : Preparation.PreparedFamily C f)
    {x : Space (a + 2)} (hx : x ∈ (preparedClockPiece P hC hopen Q).region) :
    ((preparedClockPiece P hC hopen Q).coordinate x).2 = (P.coordinate x).2 ∧
      |deriv (fun u => (preparedClockPiece P hC hopen Q).scalar (fun i => x (Fin.castAdd 2 i))
          (((preparedClockPiece P hC hopen Q).coordinate x).1, u))
          ((preparedClockPiece P hC hopen Q).coordinate x).2| ≤
        |deriv (fun u => P.scalar (fun i => x (Fin.castAdd 2 i)) ((P.coordinate x).1, u))
          (P.coordinate x).2| := by
  refine ⟨rfl, ?_⟩
  have hfn : (fun u => (preparedClockPiece P hC hopen Q).scalar (fun i => x (Fin.castAdd 2 i))
      (((preparedClockPiece P hC hopen Q).coordinate x).1, u)) =
    fun u => ((P.coordinate x).1 - Q.center (fun i => x (Fin.castAdd 2 i))) / (P.coordinate x).1 *
      P.scalar (fun i => x (Fin.castAdd 2 i)) ((P.coordinate x).1, u) := by
    funext u
    exact clockChangePiece_scalar P Q.center Q.sideSign (preparedClockDomain P hC hopen Q)
      (fun i => x (Fin.castAdd 2 i)) ((P.coordinate x).1, u)
  rw [hfn, deriv_const_mul_field, abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  have hbase : clockBasePoint P x ∈ C := hx.2
  have hpos : 0 < (clockBasePoint P x) (Fin.last a) := by
    rw [clockBasePoint_eq, Fin.snoc_last]
    exact P.positive_clock x hx.1
  have hbounds := PreparedFamily.clock_multiplier_bounds Q (clockBasePoint P x) hbase hpos
  rw [clockBasePoint_eq, Fin.snoc_last, Fin.init_snoc] at hbounds
  exact hbounds.2

end Hilbert16.ResonantRedo
