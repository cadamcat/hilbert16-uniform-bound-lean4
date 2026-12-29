import Hilbert16.TerminalModels.ChartClockFloors
import Hilbert16.TerminalModels.ContactBoxForm
import Hilbert16.ScalarSubdivision.CoverAssembly
/-! # Upper band and contact bins above a positive chart-clock floor

A realized chart clock on the positive-floor base is at least the floor.
From the floor through a fixed ratio, finitely many contact bins cover it,
including the floor itself. Above that ratio the point stays in the upper
band. The baselines are multiples of the floor, and only their count
depends on the ratio threshold.
Source: 09-subdivision.tex:113–146.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)
open Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Contact charts cover every ratio from the floor through `θ`, including
the floor. -/
theorem exists_floor_contact_cover_ge (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {f : Space a → ℝ} (hf : GloballySubanalyticOn B f)
    (hfp : ∀ p ∈ B, 0 < f p) {θ ρ : ℝ} (_hθ : 1 ≤ θ) (hρ : 0 < ρ) :
    ∃ q : ℕ, ∃ k : Fin q → ℝ, (∀ i, 0 < k i) ∧
      ∀ x ∈ P.region, (fun i => x (Fin.castAdd 2 i)) ∈ B →
        1 ≤ (P.coordinate x).1 / f (fun i => x (Fin.castAdd 2 i)) →
        (P.coordinate x).1 / f (fun i => x (Fin.castAdd 2 i)) ≤ θ →
        ∃ i, x ∈ (contactClockPiece P (scaledCeiling_definable hf (k i)) ρ).region := by
  obtain ⟨q, k, hk, hcover⟩ := exists_contact_baselines (lo := 1) (hi := θ) one_pos hρ
  refine ⟨q, k, hk, fun x hx hp hlo hhi => ?_⟩
  have hf0 := hfp _ hp
  obtain ⟨i, hi⟩ := hcover _
    (show (P.coordinate x).1 / f (fun j => x (Fin.castAdd 2 j)) ∈ Icc 1 θ from
      ⟨hlo, hhi⟩)
  refine ⟨i, hx, hp, ?_, ?_⟩
  · exact (lt_div_iff₀ hf0).mp hi.1
  · have hright : (P.coordinate x).1 < (1 + ρ) * k i * f (fun j => x (Fin.castAdd 2 j)) :=
      (div_lt_iff₀ hf0).mp hi.2
    simpa [mul_assoc] using hright

end Hilbert16.TerminalModels
