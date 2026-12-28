import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CauchyJetBounds
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.RealHolomorphicJets
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
import Hilbert16.ScalarSubdivision.ScalarStateJets
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
/-! # Actual state jet sums and comparison with the box scale -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem scalarCoordinateTuple_eq_snoc (P : ScalarIdentityPiece A) (x : Space (a + 2)) :
    scalarCoordinateTuple P x = Fin.snoc
      (Fin.snoc (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1) (P.coordinate x).2 :=
  scalarStateTuple_eq _ _ _

theorem scalarStateJet_eq_boxRealJet (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {x : Space (a + 2)} (hx : x ∈ P.region) (k : ℕ) :
    scalarStateJet P k (scalarCoordinateTuple P x) =
      boxRealJet B k (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 (P.coordinate x).2 := by
  have heq := UniformBoxForm.extension_eq_coordinateValue_near P B
    (show scalarCoordinateTuple P x ∈ scalarCoordinateDomain P from ⟨x, hx, rfl⟩)
  simp only [scalarCoordinateTuple_eq_snoc, Fin.init_snoc, Fin.snoc_last] at heq
  simp only [scalarStateJet, lastCoordinateJet, scalarCoordinateTuple_eq_snoc,
    Fin.init_snoc, Fin.snoc_last, boxRealJet]
  rw [heq.iteratedDeriv_eq k]
  exact real_iteratedDeriv_eq_complex_re (B.analytic _ _) k _
    (by linarith [(B.estimates x hx).1, B.radius_positive])

theorem scalarStateJet_abs_eq_norm (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {x : Space (a + 2)} (hx : x ∈ P.region) (k : ℕ) :
    |scalarStateJet P k (scalarCoordinateTuple P x)| =
      ‖iteratedDeriv k (B.extension (fun j => x (Fin.castAdd 2 j))
        (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ := by
  rw [scalarStateJet_eq_boxRealJet P B hx k]
  exact boxRealJet_abs_eq_norm B hx k
    (by linarith [(B.estimates x hx).1, B.radius_positive])

def scalarJetSum (P : ScalarIdentityPiece A) (m : ℕ) (y : Space (a + 2)) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), |scalarStateJet P j y|

theorem scalarJetSum_definable (P : ScalarIdentityPiece A) (B : UniformBoxForm P) (m : ℕ) :
    GloballySubanalyticOn (scalarCoordinateDomain P) (scalarJetSum P m) :=
  globallySubanalyticOn_finset_sum (scalarCoordinateDomain_definable P) _ _
    (fun j _ => globallySubanalyticOn_abs (scalarStateJet_definable P B j))

def boxJetSumConstant {P : ScalarIdentityPiece A} (B : UniformBoxForm P) : ℝ :=
  1 + ∑ j ∈ Finset.range (B.order + 1), j.factorial * B.constant / (B.radius / 4) ^ j

theorem boxJetSumConstant_positive {P : ScalarIdentityPiece A} (B : UniformBoxForm P) :
    0 < boxJetSumConstant B := by
  have hC := B.constant_positive
  have hR := B.radius_positive
  have hs : 0 ≤ ∑ j ∈ Finset.range (B.order + 1),
      (j.factorial : ℝ) * B.constant / (B.radius / 4) ^ j := by
    apply Finset.sum_nonneg
    intro j _
    positivity
  unfold boxJetSumConstant
  linarith

/-- The sum of actual definable jets is uniformly comparable with the
possibly nondefinable scale carried by the input box.
Source: 09-subdivision.tex:355–363. -/
theorem scalarJetSum_bounds (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 ≤
      scalarJetSum P B.order (scalarCoordinateTuple P x) ∧
    scalarJetSum P B.order (scalarCoordinateTuple P x) ≤
      boxJetSumConstant B * B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 := by
  have heq : scalarJetSum P B.order (scalarCoordinateTuple P x) =
      ∑ j ∈ Finset.range (B.order + 1),
        ‖iteratedDeriv j (B.extension (fun j => x (Fin.castAdd 2 j))
          (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ := by
    apply Finset.sum_congr rfl
    intro j _
    exact scalarStateJet_abs_eq_norm P B hx j
  refine ⟨by rw [heq]; exact (B.estimates x hx).2.2, ?_⟩
  rw [heq]
  calc
    _ ≤ ∑ j ∈ Finset.range (B.order + 1),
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
    _ = (∑ j ∈ Finset.range (B.order + 1),
        (j.factorial : ℝ) * B.constant / (B.radius / 4) ^ j) *
          B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 := by
      rw [Finset.sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (le_of_lt (B.scale_positive x hx))
      unfold boxJetSumConstant
      linarith

theorem scalarJetSum_bounds_onDomain (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {y : Space (a + 2)} (hy : y ∈ scalarCoordinateDomain P) :
    B.scale (Fin.init (Fin.init y)) ((Fin.init y) (Fin.last a)) ≤ scalarJetSum P B.order y ∧
    scalarJetSum P B.order y ≤ boxJetSumConstant B *
      B.scale (Fin.init (Fin.init y)) ((Fin.init y) (Fin.last a)) := by
  obtain ⟨x, hx, rfl⟩ := hy
  simpa only [scalarCoordinateTuple_eq_snoc, Fin.init_snoc, Fin.snoc_last] using
    scalarJetSum_bounds P B hx

#print axioms scalarStateJet_eq_boxRealJet
#print axioms scalarStateJet_abs_eq_norm
#print axioms scalarJetSum_definable
#print axioms boxJetSumConstant_positive
#print axioms scalarJetSum_bounds
#print axioms scalarJetSum_bounds_onDomain

end Hilbert16.ScalarSubdivision
