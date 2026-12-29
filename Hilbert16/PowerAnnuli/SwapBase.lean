import Hilbert16.PowerAnnuli.ClassCovers
/-!
# The ratio of the power-swap annulus

For annulus data `DU = k T F(X)` (time power one, state power zero) the ratio
`r = |k| T / U` sorts subarcs into six classes by its values at the two ends
against a small threshold `δ`.
Source: 10-terminal.tex:378-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The ratio `r = |k| T / U` of annulus data at a point of the piece. -/
def swapRatio {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (x : Space (a + 2)) : ℝ :=
  |N.amplitude (fun j => x (Fin.castAdd 2 j))| * (P.coordinate x).1 / (P.coordinate x).2

/-- The ratio at a point of a trajectory of a field. -/
def ratioAt {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (V : PolynomialVectorField) (z : Plane) : ℝ :=
  swapRatio N (Fin.append (A.parameter V) (planeCoordinates z))

/-- The six ratio classes of a pair of end ratios. -/
def tinyClass (δ r s : ℝ) : Prop := max r s ≤ 2 * δ
def hugeClass (δ r s : ℝ) : Prop := 1 / (2 * δ) ≤ min r s
def comparableClass (δ r s : ℝ) : Prop := δ ≤ min r s ∧ max r s ≤ 1 / δ

theorem swapRatio_pos {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (x : Space (a + 2)) (hx : x ∈ P.region) : 0 < swapRatio N x := by
  unfold swapRatio
  have hτ := P.positive_clock x hx
  have hu := N.positive_state x hx
  have hA := abs_pos.mpr (N.amplitude_nonzero x hx)
  positivity

end Hilbert16.PowerAnnuli
