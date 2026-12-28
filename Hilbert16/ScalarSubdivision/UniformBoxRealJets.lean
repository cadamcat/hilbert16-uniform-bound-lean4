import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.CauchyJetBounds
import Hilbert16.ScalarSubdivision.RealHolomorphicJets
import Hilbert16.ScalarSubdivision.ScalarChartRooms
/-! # Real jets and uniform variation of an actual scalar box -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

def boxRealJet (B : UniformBoxForm P) (n : ℕ) (p : Space a) (τ t : ℝ) : ℝ :=
  (iteratedDeriv n (B.extension p τ) (t : ℂ)).re

def boxJetVariationConstant (B : UniformBoxForm P) (n : ℕ) : ℝ :=
  (n + 1).factorial * B.constant / (B.radius / 4) ^ (n + 1)

theorem boxJetVariationConstant_positive (B : UniformBoxForm P) (n : ℕ) :
    0 < boxJetVariationConstant B n := by
  apply div_pos (mul_pos _ B.constant_positive) (pow_pos (by linarith [B.radius_positive]) _)
  exact_mod_cast Nat.factorial_pos (n + 1)

/-- Every actual box extension is real on its full real state diameter.
Source: 09-subdivision.tex:365–379. -/
theorem UniformBoxForm.extension_im_eq_zero (B : UniformBoxForm P)
    {x : Space (a + 2)} (hx : x ∈ P.region) {t : ℝ} (ht : |t| < 2 * B.radius) :
    (B.extension (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 (t : ℂ)).im = 0 := by
  apply holomorphic_real_of_real_near (B.analytic _ _)
    (show |(P.coordinate x).2| < 2 * B.radius by
      linarith [(B.estimates x hx).1, B.radius_positive])
    (UniformBoxForm.extension_real_near B hx) t ht

theorem UniformBoxForm.jet_im_eq_zero (B : UniformBoxForm P)
    {x : Space (a + 2)} (hx : x ∈ P.region) (n : ℕ)
    {t : ℝ} (ht : |t| < 2 * B.radius) :
    (iteratedDeriv n (B.extension (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1) (t : ℂ)).im = 0 :=
  holomorphic_jets_im_eq_zero (B.analytic _ _)
    (fun _ ht => UniformBoxForm.extension_im_eq_zero B hx ht) n t ht

theorem boxRealJet_abs_eq_norm (B : UniformBoxForm P)
    {x : Space (a + 2)} (hx : x ∈ P.region) (n : ℕ)
    {t : ℝ} (ht : |t| < 2 * B.radius) :
    |boxRealJet B n (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 t| =
      ‖iteratedDeriv n (B.extension (fun j => x (Fin.castAdd 2 j))
        (P.coordinate x).1) (t : ℂ)‖ := by
  have him := UniformBoxForm.jet_im_eq_zero B hx n ht
  have heq : ((boxRealJet B n (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 t : ℝ) : ℂ) =
      iteratedDeriv n (B.extension (fun j => x (Fin.castAdd 2 j))
        (P.coordinate x).1) (t : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using him.symm
  rw [← heq, Complex.norm_real, Real.norm_eq_abs]

theorem boxRealJet_hasDerivAt (B : UniformBoxForm P)
    (p : Space a) (τ : ℝ) (n : ℕ) {t : ℝ} (ht : |t| < 2 * B.radius) :
    HasDerivAt (boxRealJet B n p τ) (boxRealJet B (n + 1) p τ t) t := by
  apply (holomorphic_jet_hasDerivAt (B.analytic p τ) n ?_).real_of_complex
  simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using ht

/-- A single constant, independent of parameters and clock, bounds the
variation of each real state jet relative to the actual positive scale.
Source: 09-subdivision.tex:360–379,414–419. -/
theorem boxRealJet_variation (B : UniformBoxForm P)
    {x : Space (a + 2)} (hx : x ∈ P.region) (n : ℕ) {t u : ℝ}
    (ht : |t| ≤ 3 * B.radius / 2) (hu : |u| ≤ 3 * B.radius / 2) :
    |boxRealJet B n (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 t -
      boxRealJet B n (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 u| ≤
        boxJetVariationConstant B n *
          B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 * |t - u| := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let τ := (P.coordinate x).1
  have ht' : ‖(t : ℂ)‖ ≤ 3 * B.radius / 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using ht
  have hu' : ‖(u : ℂ)‖ ≤ 3 * B.radius / 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hu
  have hbound := cauchy_inner_jet_variation B.radius_positive (B.analytic p τ)
    (B.estimates x hx).2.1 hu' ht' n
  have hreal := Complex.abs_re_le_norm
    (iteratedDeriv n (B.extension p τ) (t : ℂ) - iteratedDeriv n (B.extension p τ) (u : ℂ))
  change |(iteratedDeriv n (B.extension p τ) (t : ℂ)).re -
    (iteratedDeriv n (B.extension p τ) (u : ℂ)).re| ≤ _
  apply hreal.trans
  apply hbound.trans_eq
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  unfold boxJetVariationConstant
  ring

#print axioms UniformBoxForm.extension_im_eq_zero
#print axioms UniformBoxForm.jet_im_eq_zero
#print axioms boxRealJet_abs_eq_norm
#print axioms boxRealJet_hasDerivAt
#print axioms boxRealJet_variation

end Hilbert16.ScalarSubdivision
