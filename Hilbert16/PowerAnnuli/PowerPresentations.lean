import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClockPowerChange
import Hilbert16.PowerAnnuli.GeneralSwap
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Literal chart presentations after the power coordinate changes

The clock change `T = τ^c` is a prepared clock change with unit one, and the
exchange of clock and state swaps the two chart slots.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The constant bounded analytic operation one on the zero-dimensional space. -/
def unitOperation : BoundedAnalyticOperation 0 where
  center := 0
  radius := 1
  radius_positive := one_pos
  value := fun _ => 1
  analytic := analyticOnNhd_const

theorem mem_ball_space_zero (v w : Space 0) {r : ℝ} (hr : 0 < r) : v ∈ ball w r := by
  have h : v = w := Subsingleton.elim v w
  subst h
  exact mem_ball_self hr

/-- The literal chart presentation after the clock change `T = τ^c`. -/
def powClockPresentation {P : ScalarIdentityPiece A} {c : ℚ} (hc : c ≠ 0)
    (L : LiteralChartPresentation P) : LiteralChartPresentation (powClockPiece (P := P) hc) :=
  LiteralChartPresentation.of_clock_prepared (P := P) (Q := powClockPiece (P := P) hc)
    (fun _ hx => hx) (fun _ => 1) c (m := 0) Fin.elim0 Fin.elim0 (fun _ => 1) (k := 1)
    (fun _ => unitOperation) (fun _ => rfl)
    (fun _ _ => ⟨0, mem_ball_space_zero _ _ one_pos⟩)
    (fun x _ => by
      show (Real.rpow (P.coordinate x).1 (c : ℝ), (P.coordinate x).2) =
        (1 * Real.rpow (P.coordinate x).1 (c : ℝ) * 1, (P.coordinate x).2)
      rw [one_mul, mul_one])
    L

/-- The literal chart presentation of the exchanged piece. -/
def swapPresentation {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (hε : ε ≤ 1 / 2) (L : LiteralChartPresentation P) :
    LiteralChartPresentation (dataSwapPiece N hε) :=
  LiteralChartPresentation.of_swap (P := P) (Q := dataSwapPiece N hε) (fun _ hx => hx)
    (fun _ _ => rfl) L

end Hilbert16.PowerAnnuli
