import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
/-! # Increments of the lateral logarithm along a segment -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. (1) `G.derivative` gives `HasDerivAt L ζ⁻¹ ζ` on the segment (`hseg`), with
`‖ζ⁻¹‖ ≤ 1 / r` (`hfar`); the segment is convex, so
`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` (on `segment ℂ p p'`, written as the
image of `[0,1]`) gives `‖L p' - L p‖ ≤ ‖p' - p‖ / r`. (2) `G.exponential` at `p` and `p'`
gives `exp (L ζ) = ζ`, so `‖ζ‖ = exp (re (L ζ))` (`Complex.norm_exp`) and
`re (L ζ) = log ‖ζ‖` (`Real.log_exp`); subtract. -/
private lemma residual_log_re (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R) {w : ℂ}
    (hw : w ∈ G.domain upper q R) :
    (G.logarithm upper q R w).re = Real.log ‖w‖ := by
  have hexp := G.exponential upper q R w hq hR hw
  have hnorm : ‖Complex.exp (G.logarithm upper q R w)‖ = ‖w‖ := by rw [hexp]
  rw [Complex.norm_exp] at hnorm
  rw [← hnorm, Real.log_exp]

/-- Along a segment of the extended polygon staying at modulus at least `r`, the lateral
logarithm moves by at most the length over `r`, and its real part moves by the logarithm of
the ratio of the moduli. Source: `06-additive.tex:206–213,333–347`. -/
theorem residual_log_segment (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R) {p p' : ℂ} {r : ℝ} (hr : 0 < r)
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, p + (τ : ℂ) * (p' - p) ∈ G.domain upper q R)
    (hfar : ∀ τ ∈ Icc (0 : ℝ) 1, r ≤ ‖p + (τ : ℂ) * (p' - p)‖) :
    ‖G.logarithm upper q R p' - G.logarithm upper q R p‖ ≤ ‖p' - p‖ / r ∧
      (G.logarithm upper q R p' - G.logarithm upper q R p).re = Real.log ‖p'‖ - Real.log ‖p‖ := by
  have hp_dom : p ∈ G.domain upper q R := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
    have := hseg 0 h0
    simpa using this
  have hp'_dom : p' ∈ G.domain upper q R := by
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    have := hseg 1 h1
    simpa using this
  have hre : (G.logarithm upper q R p' - G.logarithm upper q R p).re =
      Real.log ‖p'‖ - Real.log ‖p‖ := by
    rw [Complex.sub_re, residual_log_re G upper q R hq hR hp'_dom,
        residual_log_re G upper q R hq hR hp_dom]
  refine ⟨?_, hre⟩
  let φ : ℝ → ℂ := fun s => G.logarithm upper q R (p + (s : ℂ) * (p' - p))
  have hγ (s : ℝ) :
      HasDerivAt (fun t : ℝ => p + (t : ℂ) * (p' - p)) (p' - p) s := by
    have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := by
      change HasDerivAt (fun t : ℝ => Complex.ofRealCLM t) (Complex.ofRealCLM 1) s
      exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa using (hcast.mul_const (p' - p)).const_add p
  have hφ : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ((p + (s : ℂ) * (p' - p))⁻¹ * (p' - p)) s := by
    intro s hs
    have hL := G.derivative upper q R (p + (s : ℂ) * (p' - p)) hq hR (hseg s hs)
    exact hL.comp s (hγ s)
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖(p + (s : ℂ) * (p' - p))⁻¹ * (p' - p)‖ ≤ ‖p' - p‖ / r := by
    intro s hs
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    have hpos : 0 < ‖p + (s : ℂ) * (p' - p)‖ := hr.trans_le (hfar s hs_icc)
    have hinv : ‖p + (s : ℂ) * (p' - p)‖⁻¹ ≤ r⁻¹ :=
      (inv_le_inv₀ hpos hr).mpr (hfar s hs_icc)
    calc ‖(p + (s : ℂ) * (p' - p))⁻¹ * (p' - p)‖
        = ‖(p + (s : ℂ) * (p' - p))⁻¹‖ * ‖p' - p‖ := norm_mul _ _
      _ = ‖p + (s : ℂ) * (p' - p)‖⁻¹ * ‖p' - p‖ := by rw [norm_inv]
      _ ≤ r⁻¹ * ‖p' - p‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      _ = ‖p' - p‖ / r := by rw [mul_comm, div_eq_mul_inv]
  have hseg_le := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := φ) (f' := fun s => (p + (s : ℂ) * (p' - p))⁻¹ * (p' - p))
    (C := ‖p' - p‖ / r)
    (fun s hs => (hφ s hs).hasDerivWithinAt)
    hbound
  have hφ1 : φ 1 = G.logarithm upper q R p' := by
    dsimp [φ]
    ring_nf
  have hφ0 : φ 0 = G.logarithm upper q R p := by
    dsimp [φ]
    ring_nf
  simpa only [hφ1, hφ0] using hseg_le

end Hilbert16.AdditiveB
