import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.CauchyJetBounds
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
import Hilbert16.ScalarSubdivision.ScalarJetBounds
import Hilbert16.ScalarSubdivision.ScalarStateJets
/-! # Cauchy bounds for arbitrary finite sums of actual box jets -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

def boxHigherJetConstant (B : UniformBoxForm P) (m : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range (m + 1), j.factorial * B.constant / (B.radius / 4) ^ j

theorem boxHigherJetConstant_positive (B : UniformBoxForm P) (m : ℕ) :
    0 < boxHigherJetConstant B m := by
  have hC := B.constant_positive
  have hR := B.radius_positive
  have hs : 0 ≤ ∑ j ∈ Finset.range (m + 1),
      (j.factorial : ℝ) * B.constant / (B.radius / 4) ^ j := by
    apply Finset.sum_nonneg
    intro j _
    positivity
  unfold boxHigherJetConstant
  linarith

/-- Cauchy's estimate controls every prescribed finite jet sum, including
orders above the box's selected lower-bound order.
Source: 09-subdivision.tex:355–363. -/
theorem boxHigherJetSum_bound (B : UniformBoxForm P) (m : ℕ)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    (∑ j ∈ Finset.range (m + 1),
      ‖iteratedDeriv j (B.extension (fun j => x (Fin.castAdd 2 j))
        (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖) ≤
      boxHigherJetConstant B m * B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 := by
  calc
    _ ≤ ∑ j ∈ Finset.range (m + 1),
        ((j.factorial : ℝ) * B.constant / (B.radius / 4) ^ j) *
          B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 := by
      apply Finset.sum_le_sum
      intro j _
      have h := cauchy_inner_jet_bound B.radius_positive (B.analytic _ _)
        (B.estimates x hx).2.1
        (show ‖((P.coordinate x).2 : ℂ)‖ ≤ 3 * B.radius / 2 by
          rw [Complex.norm_real, Real.norm_eq_abs]
          linarith [(B.estimates x hx).1, B.radius_positive]) j
      convert h using 1 <;> ring
    _ = (∑ j ∈ Finset.range (m + 1),
        (j.factorial : ℝ) * B.constant / (B.radius / 4) ^ j) *
          B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 := by
      rw [Finset.sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (le_of_lt (B.scale_positive x hx))
      unfold boxHigherJetConstant
      linarith

theorem scalarJetSum_upper_bound (B : UniformBoxForm P) (m : ℕ)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    scalarJetSum P m (scalarCoordinateTuple P x) ≤
      boxHigherJetConstant B m * B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 := by
  have heq : scalarJetSum P m (scalarCoordinateTuple P x) =
      ∑ j ∈ Finset.range (m + 1),
        ‖iteratedDeriv j (B.extension (fun j => x (Fin.castAdd 2 j))
          (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ := by
    apply Finset.sum_congr rfl
    intro j _
    exact scalarStateJet_abs_eq_norm P B hx j
  rw [heq]
  exact boxHigherJetSum_bound B m hx

#print axioms boxHigherJetConstant_positive
#print axioms boxHigherJetSum_bound
#print axioms scalarJetSum_upper_bound

end Hilbert16.ScalarSubdivision
