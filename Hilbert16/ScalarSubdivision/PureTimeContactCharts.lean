import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.PureTimeContact
/-! # Finite physical contact charts for a nonsmall time argument -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

theorem contactBaseline_definable {a : ℕ} {B : Set (Space a)} {b : Space a → ℝ}
    (hb : GloballySubanalyticOn B b) (r : ℚ) (k : ℝ) :
    GloballySubanalyticOn B (fun p => k * contactScale (b p) (r : ℝ)) := by
  have hscale := contactScale_definable hb r
  have h := globallySubanalyticOn_polynomial_operation (globallySubanalyticOn_domain hb)
    (fun _ : Fin 1 => fun p => contactScale (b p) (r : ℝ)) (fun _ => hscale)
    (MvPolynomial.C k * MvPolynomial.X 0)
  simpa only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] using h

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def pureTimeContactPiece (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {b : Space a → ℝ} (hb : GloballySubanalyticOn B b) (r : ℚ) (k η : ℝ) :
    ScalarIdentityPiece A :=
  contactClockPiece P (contactBaseline_definable hb r k) η

/-- A single bounded nonsmall pure-time argument supplies finitely many
actual contact charts. Every selected point lies in an open physical
piece with its exact Euler-clock field identity.
Source: 09-subdivision.tex:107–146. -/
theorem exists_pureTimeContactPieces (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {b : Space a → ℝ} (hb : GloballySubanalyticOn B b) (r : ℚ) (hr : r ≠ 0)
    {δ M η : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hη : 0 < η) :
    ∃ q : ℕ, ∃ k : Fin q → ℝ, (∀ i, 0 < k i) ∧
      ∀ x ∈ P.region, (fun j => x (Fin.castAdd 2 j)) ∈ B →
        δ ≤ |b (fun j => x (Fin.castAdd 2 j))| * Real.rpow (P.coordinate x).1 (r : ℝ) →
        |b (fun j => x (Fin.castAdd 2 j))| * Real.rpow (P.coordinate x).1 (r : ℝ) ≤ M →
        ∃ i, x ∈ (pureTimeContactPiece P hb r (k i) η).region := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  obtain ⟨q, k, hk, hcover⟩ := exists_pureTime_contact_bins hr' hδ hM hη
  refine ⟨q, k, hk, fun x hx hp hl hu => ?_⟩
  have hbne : b (fun j => x (Fin.castAdd 2 j)) ≠ 0 := by
    intro hz
    rw [hz, abs_zero, zero_mul] at hl
    exact (not_le_of_gt hδ) hl
  obtain ⟨i, hi⟩ := hcover _ _ hbne (P.positive_clock x hx) hl hu
  refine ⟨i, hx, hp, sub_pos.mp hi.1, ?_⟩
  have hbaseline := mul_pos (hk i) (contactScale_positive hbne (r : ℝ))
  have h := (div_lt_iff₀ hbaseline).mp hi.2
  nlinarith

end Hilbert16.ScalarSubdivision
