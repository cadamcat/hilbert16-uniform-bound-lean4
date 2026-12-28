import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.CenteredRationalBins
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
/-! # Uniform box estimates on smaller recentered state disks -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

theorem complex_add_mem_larger_disk {c r R : ℝ} {z : ℂ}
    (hroom : |c| + 2 * r ≤ 2 * R) (hz : z ∈ Metric.ball 0 (2 * r)) :
    z + (c : ℂ) ∈ Metric.ball 0 (2 * R) := by
  rw [Metric.mem_ball, dist_zero_right] at hz ⊢
  calc
    ‖z + (c : ℂ)‖ ≤ ‖z‖ + |c| := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using norm_add_le z (c : ℂ)
    _ < 2 * r + |c| := by linarith
    _ ≤ 2 * R := by linarith

/-- Constant recentering preserves the scale, jet order and uniform
constant on any smaller larger disk that fits in the old disk.
Source: 09-subdivision.tex:345–347. -/
def UniformBoxForm.centeredBin (B : UniformBoxForm P) (c δ : ℝ) {r : ℝ}
    (hr : 0 < r) (hδ : δ ≤ r) (hroom : |c| + 2 * r ≤ 2 * B.radius) :
    UniformBoxForm (centeredStateBinPiece P c δ) where
  order := B.order
  radius := r
  constant := B.constant
  radius_positive := hr
  constant_positive := B.constant_positive
  scale := B.scale
  scale_positive x hx := by
    simpa only [centeredStateBinPiece_coordinate] using B.scale_positive x hx.1
  extension p τ z := B.extension p τ (z + (c : ℂ))
  analytic p τ z hz := by
    exact (B.analytic p τ _ (complex_add_mem_larger_disk hroom hz)).comp
      (f := fun w : ℂ => w + (c : ℂ)) (analyticAt_id.add analyticAt_const)
  actual x hx := by
    dsimp only
    rw [centeredStateBinPiece_scalar_at, centeredStateBinPiece_coordinate]
    simpa only [Complex.ofReal_sub, sub_add_cancel] using B.actual x hx.1
  estimates x hx := by
    obtain ⟨_, hbound, hjet⟩ := B.estimates x hx.1
    refine ⟨(centeredStateBinPiece_state_small P c δ hx).trans_le hδ, ?_, ?_⟩
    · intro z hz
      simpa only [centeredStateBinPiece_coordinate] using
        hbound _ (complex_add_mem_larger_disk hroom hz)
    · simpa only [centeredStateBinPiece_coordinate, iteratedDeriv_comp_add_const,
        Complex.ofReal_sub, sub_add_cancel] using hjet

theorem boxRealJet_centeredBin (B : UniformBoxForm P) (c δ : ℝ) {r : ℝ}
    (hr : 0 < r) (hδ : δ ≤ r) (hroom : |c| + 2 * r ≤ 2 * B.radius)
    (k : ℕ) (p : Space a) (τ s : ℝ) :
    boxRealJet (UniformBoxForm.centeredBin B c δ hr hδ hroom) k p τ s =
      boxRealJet B k p τ (s + c) := by
  simp only [boxRealJet, UniformBoxForm.centeredBin, iteratedDeriv_comp_add_const,
    Complex.ofReal_add]

#print axioms complex_add_mem_larger_disk
#print axioms UniformBoxForm.centeredBin
#print axioms boxRealJet_centeredBin

end Hilbert16.ScalarSubdivision
