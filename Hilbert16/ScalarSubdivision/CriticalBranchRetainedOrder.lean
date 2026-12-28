import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchInnerBounds
import Hilbert16.ScalarSubdivision.CriticalBranchInnerData
import Hilbert16.ScalarSubdivision.CriticalBranchInnerField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.CriticalBranchRemainders
import Hilbert16.ScalarSubdivision.InnerPolynomialBounds
import Hilbert16.ScalarSubdivision.MonicTopJets
import Hilbert16.ScalarSubdivision.ScaledTaylorRemainders
/-! # Retained-order inner jets and absolute slope bounds -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

theorem leading_scale_le_of_slope_lower {L γ α Γ : ℝ}
    (hL : L ≠ 0) (hα : 0 < α) (hslope : α ≤ |γ / L|) (hγ : |γ| ≤ Γ) :
    |L| ≤ Γ / α := by
  rw [abs_div] at hslope
  have h := (le_div_iff₀ (abs_pos.mpr hL)).mp hslope
  exact (le_div_iff₀ hα).mpr (by nlinarith)

namespace RegularCriticalBranch

/-- The actual monic top jet survives every linear drift when the state
scale is sufficiently small. This supplies the retained-order child.
Source: 09-subdivision.tex:516–520. -/
theorem retained_order_inner_bounds (C : RegularCriticalBranch P B n θ) (hn : 0 < n)
    {K H b : ℝ} (hK : 1 ≤ K) (hH : 0 < H) (hb : 0 ≤ b) :
    ∃ δ U : ℝ, 0 < δ ∧ 0 < U ∧
      ∀ q ∈ C.center.base, ∀ s : ℝ, 0 < s → s ≤ δ → C.radius q ≤ K * s →
        ∀ h γ : ℝ, h ≠ 0 → |γ / C.innerLeading q h s| ≤ b →
          (∀ z ∈ Metric.ball (0 : ℂ) (2 * H), ‖C.innerExtension q h s γ z‖ ≤ |C.innerLeading q h s| * U) ∧
          ∀ z : ℂ, ‖z‖ ≤ H →
            ((n + 1).factorial : ℝ) / 2 * |C.innerLeading q h s| ≤
              ‖iteratedDeriv (n + 1) (C.innerExtension q h s γ) z‖ := by
  let J := scaledRemainderJetConstant (n + 2) (n + 1) H C.remainderConstant
  let δ := min (min 1 (B.radius / (4 * H))) (((n + 1).factorial : ℝ) / (2 * J))
  let U := C.innerUpperConstant K H 1 b
  have hJ : 0 < J := scaledRemainderJetConstant_positive _ _ hH C.remainderConstant_positive
  have hfact : 0 < ((n + 1).factorial : ℝ) := by positivity
  have hδ : 0 < δ := lt_min (lt_min zero_lt_one (div_pos B.radius_positive (by positivity)))
    (div_pos hfact (by positivity))
  have hU : 0 < U := C.innerUpperConstant_positive (by linarith) hH zero_le_one hb
  refine ⟨δ, U, hδ, hU, ?_⟩
  intro q hq s hs hsδ hscale h γ hh hslope
  have hsone : s ≤ 1 := hsδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hroom : s * (2 * H) ≤ B.radius / 2 := by
    have h := (le_div_iff₀ (show 0 < 4 * H by positivity)).mp
      (hsδ.trans ((min_le_left _ _).trans (min_le_right _ _)))
    nlinarith
  refine ⟨fun z hz => C.innerExtension_norm_le hq hK hH hb hs hsone hroom hscale hh hslope hz, ?_⟩
  intro z hz
  obtain ⟨E, hE, heq, _, hjets⟩ := C.exists_inner_field_error hq hs hH hroom h γ
  have hmem : z ∈ Metric.ball (0 : ℂ) (2 * H) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hbudget : J * s ≤ ((n + 1).factorial : ℝ) / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * J by positivity)).mp (hsδ.trans (min_le_right _ _))
    nlinarith
  have hsmall : ‖iteratedDeriv (n + 1) E z‖ ≤ ((n + 1).factorial : ℝ) / 2 := by
    apply (Finset.single_le_sum (fun j _ => norm_nonneg (iteratedDeriv j E z))
      (Finset.mem_range.mpr (show n + 1 < n + 1 + 1 by omega))).trans
    exact (hjets (n + 1) z (by linarith)).trans hbudget
  have hmargin := inner_monic_top_jet_lower hn (C.innerCoefficients s q) E
    ((γ / C.innerLeading q h s : ℝ) : ℂ) z (hE z hmem).contDiffAt hsmall
  have hLc : (C.innerLeading q h s : ℂ) ≠ 0 := by
    exact_mod_cast C.innerLeading_ne_zero hq hh (ne_of_gt hs)
  have hfun : C.innerExtension q h s γ = fun w : ℂ => (C.innerLeading q h s : ℂ) *
      ((innerMonicPolynomial (C.innerCoefficients s q)).eval w + E w -
        ((γ / C.innerLeading q h s : ℝ) : ℂ) * w) := by
    funext w
    rw [heq w]
    push_cast
    field_simp
    <;> ring
  rw [hfun, iteratedDeriv_const_mul_field, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hmargin (abs_nonneg (C.innerLeading q h s))

end RegularCriticalBranch

#print axioms leading_scale_le_of_slope_lower
#print axioms RegularCriticalBranch.retained_order_inner_bounds

end Hilbert16.ScalarSubdivision
