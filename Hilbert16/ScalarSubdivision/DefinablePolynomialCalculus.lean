import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableTuples
/-! # Bounded polynomial composition and definable coefficient pullbacks -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

namespace DefinablePolynomialFamily

variable {n : ℕ} {B C : Set (Space n)} {P Q : Space n → Polynomial ℝ}

theorem congr (hP : DefinablePolynomialFamily B P)
    (h : ∀ x ∈ B, P x = Q x) : DefinablePolynomialFamily B Q := by
  intro k
  have hp := hP k
  unfold GloballySubanalyticOn at hp ⊢
  convert hp using 1
  ext x
  exact and_congr_right (fun hx => by dsimp only; rw [h _ hx])

theorem mono (hP : DefinablePolynomialFamily B P) (hC : GloballySubanalytic C)
    (hCB : C ⊆ B) : DefinablePolynomialFamily C P :=
  fun k => globallySubanalyticOn_mono (hP k) hC hCB

theorem finset_sum {ι : Type*} (hB : GloballySubanalytic B) (s : Finset ι)
    (P : ι → Space n → Polynomial ℝ) (hP : ∀ i ∈ s, DefinablePolynomialFamily B (P i)) :
    DefinablePolynomialFamily B (fun x => ∑ i ∈ s, P i x) := by
  intro k
  simpa only [Polynomial.finset_sum_coeff] using
    globallySubanalyticOn_finset_sum hB s (fun i x => (P i x).coeff k)
      (fun i hi => hP i hi k)

theorem pow (hB : GloballySubanalytic B) (hP : DefinablePolynomialFamily B P) (k : ℕ) :
    DefinablePolynomialFamily B (fun x => P x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using constant hB 1
  | succ k ih => simpa only [pow_succ] using ih.mul hB hP

/-- A fixed degree bound makes composition a finite polynomial operation
on the coefficient families, including all degree drops. -/
theorem comp (hB : GloballySubanalytic B) (hP : DefinablePolynomialFamily B P)
    (hQ : DefinablePolynomialFamily B Q) (N : ℕ)
    (hdegree : ∀ x ∈ B, (P x).natDegree ≤ N) :
    DefinablePolynomialFamily B (fun x => (P x).comp (Q x)) := by
  have hsum := finset_sum hB (Finset.range (N + 1))
    (fun k x => Polynomial.C ((P x).coeff k) * Q x ^ k)
    (fun k _ => (C hB (hP k)).mul hB (hQ.pow hB k))
  apply hsum.congr
  intro x hx
  symm
  conv_lhs => rw [(P x).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hdegree x hx))]
  rw [Polynomial.sum_comp]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]

theorem comp_tuple {k : ℕ} {C : Set (Space k)} (hC : GloballySubanalytic C)
    (f : Fin n → Space k → ℝ) (hf : ∀ j, GloballySubanalyticOn C (f j))
    (hmap : ∀ x ∈ C, (fun j => f j x) ∈ B) (hP : DefinablePolynomialFamily B P) :
    DefinablePolynomialFamily C (fun x => P (fun j => f j x)) := by
  intro l
  exact globallySubanalyticOn_mono (globallySubanalyticOn_comp_tuple hC f hf (hP l)) hC
    (fun x hx => ⟨hx, hmap x hx⟩)

end DefinablePolynomialFamily

#print axioms DefinablePolynomialFamily.comp
#print axioms DefinablePolynomialFamily.comp_tuple

end Hilbert16.ScalarSubdivision
