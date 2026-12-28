import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ContactCharts
/-! # Narrowing contact widths while retaining physical scalar identities -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem contactClockPiece_region_mono (P : ScalarIdentityPiece A)
    {B : Set (Space a)} {baseline : Space a → ℝ}
    (hb : GloballySubanalyticOn B baseline) {η η' : ℝ} (hη : 0 < η) (hle : η ≤ η') :
    (contactClockPiece P hb η).region ⊆ (contactClockPiece P hb η').region := by
  intro x hx
  rcases hx with ⟨hP, hB, hl, hu⟩
  have ht : 0 < baseline (fun k => x (Fin.castAdd 2 k)) := by
    by_contra h
    have hprod := mul_nonpos_of_nonneg_of_nonpos hη.le (le_of_not_gt h)
    nlinarith
  exact ⟨hP, hB, hl, hu.trans_le
    (mul_le_mul_of_nonneg_right (by linarith : 1 + η ≤ 1 + η') ht.le)⟩

theorem contactClockPiece_coordinate_width (P : ScalarIdentityPiece A)
    {B : Set (Space a)} {baseline : Space a → ℝ}
    (hb : GloballySubanalyticOn B baseline) (η η' : ℝ) :
    (contactClockPiece P hb η).coordinate = (contactClockPiece P hb η').coordinate := rfl

theorem contactClockPiece_scalar_width (P : ScalarIdentityPiece A)
    {B : Set (Space a)} {baseline : Space a → ℝ}
    (hb : GloballySubanalyticOn B baseline) (η η' : ℝ) :
    (contactClockPiece P hb η).scalar = (contactClockPiece P hb η').scalar := rfl

#print axioms contactClockPiece_region_mono

end Hilbert16.ScalarSubdivision
