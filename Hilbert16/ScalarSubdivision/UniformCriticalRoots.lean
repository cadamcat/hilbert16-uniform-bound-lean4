import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.RealRootMargins
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
/-! # Uniform nearby critical roots of actual scalar boxes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- A selected derivative margin fixes a positive root radius and lower-jet
cutoff before the parameter, clock and actual state are selected. The root
belongs to the original complex extension and retains half the margin.
Source: 09-subdivision.tex:365–379,403–408. -/
theorem UniformBoxForm.critical_root_thresholds (B : UniformBoxForm P) (n : ℕ)
    (θ η : ℝ) (hθ : 0 < θ) (hη : 0 < η) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ r ≤ B.radius / 2 ∧ r < η ∧
      ∀ x ∈ P.region,
        let p := fun j : Fin a => x (Fin.castAdd 2 j)
        let τ := (P.coordinate x).1
        let u := (P.coordinate x).2
        let L := B.scale p τ
        θ * L ≤ ‖iteratedDeriv (n + 1) (B.extension p τ) (u : ℂ)‖ →
        ‖iteratedDeriv n (B.extension p τ) (u : ℂ)‖ < δ * L →
        ∃ c ∈ Ioo (u - r) (u + r),
          iteratedDeriv n (B.extension p τ) (c : ℂ) = 0 ∧
          θ * L / 2 ≤ ‖iteratedDeriv (n + 1) (B.extension p τ) (c : ℂ)‖ ∧
          |c - u| < η ∧
          ∀ w ∈ Icc (u - r) (u + r),
            iteratedDeriv n (B.extension p τ) (w : ℂ) = 0 → w = c := by
  let C := boxJetVariationConstant B (n + 1)
  have hC : 0 < C := boxJetVariationConstant_positive B (n + 1)
  let r : ℝ := min (B.radius / 2) (min (η / 2) (θ / (2 * (C + 1))))
  have hr : 0 < r := lt_min (half_pos B.radius_positive)
    (lt_min (half_pos hη) (div_pos hθ (by positivity)))
  have hrR : r ≤ B.radius / 2 := min_le_left _ _
  have hrη : r < η :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη)
  have hCr : C * r ≤ θ / 2 := by
    have hb : r ≤ θ / (2 * (C + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hb' := (le_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp hb
    nlinarith
  refine ⟨r, θ * r / 4, hr, by positivity, hrR, hrη, ?_⟩
  intro x hx
  dsimp only
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let τ := (P.coordinate x).1
  let u := (P.coordinate x).2
  let L := B.scale p τ
  intro hlarge hsmall
  change θ * L ≤ ‖iteratedDeriv (n + 1) (B.extension p τ) (u : ℂ)‖ at hlarge
  change ‖iteratedDeriv n (B.extension p τ) (u : ℂ)‖ < (θ * r / 4) * L at hsmall
  have hL : 0 < L := B.scale_positive x hx
  have hu : |u| < B.radius := (B.estimates x hx).1
  have hu2 : |u| < 2 * B.radius := by linarith [B.radius_positive]
  have hroom (t : ℝ) (ht : t ∈ Icc (u - r) (u + r)) : |t| ≤ 3 * B.radius / 2 := by
    obtain ⟨hul, hur⟩ := abs_lt.mp hu
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hroom2 (t : ℝ) (ht : t ∈ Icc (u - r) (u + r)) : |t| < 2 * B.radius :=
    (hroom t ht).trans_lt (by linarith [B.radius_positive])
  have hlarge' : θ * L ≤ |boxRealJet B (n + 1) p τ u| := by
    rwa [boxRealJet_abs_eq_norm B hx (n + 1) hu2]
  have hvariation (t : ℝ) (ht : t ∈ Icc (u - r) (u + r)) :
      |boxRealJet B (n + 1) p τ t - boxRealJet B (n + 1) p τ u| ≤ θ * L / 2 := by
    have hb := boxRealJet_variation B hx (n + 1) (hroom t ht)
      (hu.le.trans (by linarith [B.radius_positive]))
    change |boxRealJet B (n + 1) p τ t - boxRealJet B (n + 1) p τ u| ≤
      C * L * |t - u| at hb
    have hdist : |t - u| ≤ r := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc
      _ ≤ C * L * |t - u| := hb
      _ ≤ C * L * r := mul_le_mul_of_nonneg_left hdist (mul_nonneg hC.le hL.le)
      _ = (C * r) * L := by ring
      _ ≤ (θ / 2) * L := mul_le_mul_of_nonneg_right hCr hL.le
      _ = θ * L / 2 := by ring
  have hsmall' : |boxRealJet B n p τ u| < (θ * L / 2) * r := by
    rw [boxRealJet_abs_eq_norm B hx n hu2]
    apply hsmall.trans
    nlinarith [mul_pos (mul_pos hθ hr) hL]
  obtain ⟨c, hc, hzero, hmargin, _hdistance, hunique⟩ :=
    exists_unique_root_of_derivative_variation hr (mul_pos hθ hL)
      (fun t ht => boxRealJet_hasDerivAt B p τ n (hroom2 t ht))
      hlarge' hvariation hsmall'
  have hcroom := hroom2 c (Ioo_subset_Icc_self hc)
  refine ⟨c, hc, ?_, ?_, ?_, ?_⟩
  · apply Complex.ext
    · exact hzero
    · exact UniformBoxForm.jet_im_eq_zero B hx n hcroom
  · rwa [boxRealJet_abs_eq_norm B hx (n + 1) hcroom] at hmargin
  · have hclose : |c - u| < r := abs_lt.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
    exact hclose.trans hrη
  · intro w hw hwzero
    apply hunique w hw
    exact congrArg Complex.re hwzero

#print axioms UniformBoxForm.critical_root_thresholds

end Hilbert16.ScalarSubdivision
