import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.TerminalAnnuli.AnnulusData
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
def tinyComparableClass (δ r s : ℝ) : Prop :=
  min r s < δ ∧ 2 * δ < max r s ∧ max r s ≤ 1 / δ
def comparableHugeClass (δ r s : ℝ) : Prop :=
  δ ≤ min r s ∧ min r s < 1 / (2 * δ) ∧ 1 / δ < max r s
def tinyHugeClass (δ r s : ℝ) : Prop := min r s < δ ∧ 1 / δ < max r s

theorem ratio_classes (δ r s : ℝ) :
    tinyClass δ r s ∨ hugeClass δ r s ∨ comparableClass δ r s ∨
      tinyComparableClass δ r s ∨ comparableHugeClass δ r s ∨ tinyHugeClass δ r s := by
  unfold tinyClass hugeClass comparableClass tinyComparableClass comparableHugeClass
    tinyHugeClass
  by_cases h1 : max r s ≤ 2 * δ
  · exact Or.inl h1
  push Not at h1
  by_cases h2 : min r s < δ
  · by_cases h3 : max r s ≤ 1 / δ
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, lt_of_not_ge h3⟩))))
  push Not at h2
  by_cases h3 : max r s ≤ 1 / δ
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
  push Not at h3
  by_cases h4 : min r s < 1 / (2 * δ)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h4, h3⟩))))
  · exact Or.inr (Or.inl (le_of_not_gt h4))

theorem swapRatio_pos {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (x : Space (a + 2)) (hx : x ∈ P.region) : 0 < swapRatio N x := by
  unfold swapRatio
  have hτ := P.positive_clock x hx
  have hu := N.positive_state x hx
  have hA := abs_pos.mpr (N.amplitude_nonzero x hx)
  positivity

end Hilbert16.PowerAnnuli
