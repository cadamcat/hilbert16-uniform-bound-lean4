import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationDecay
import Hilbert16.ImplicitRoots.InterpolationFunctions
/-! # Individual return of original interpolants on their full complex strip -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter Metric Hilbert16.ImplicitRoots
open scoped Topology

/-- A fixed finite-bump interpolant returns uniformly in the imaginary
coordinate of its ORIGINAL strip. The starting point depends on the
individual coefficients and the new ordinary neighborhood.
Source: 04-calculus.tex:711–727,751–786. -/
theorem LowerJetInterpolant.uniform_strip_return {n : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} {S : OrdinaryInterpolationScheme Q}
    {D : OrdinaryInterpolationDatum Q} {c₀ : ℝ} (hc₀ : 0 < c₀) (hscale : c₀ ≤ S.scale)
    (I : LowerJetInterpolant Q D S.scale c₀ S.constant) :
    ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, ∀ z : ℂ, z ∈ interpolationStrip Q.width → s ≤ z.re →
      ‖I.test.value z - (fun j => (b j : ℂ))‖ < ε := by
  intro ε hε
  let K := ‖D.jet 0 - b‖ + iSize Q I.coefficient I.evenCorrection I.oddCorrection
  have hK : 0 ≤ K := add_nonneg (norm_nonneg _) (iSize_nonneg _ _ _ _)
  let tailBound : ℝ → ℝ := fun u => 1 / (c₀ * (u - D.anchor)) ^ 2 * K
  have hlim : Tendsto tailBound atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_inv_sq_shift (s := D.anchor) hc₀).mul_const K
  have hsmall : ∀ᶠ u in atTop, tailBound u < ε :=
    hlim.eventually (isOpen_Iio.mem_nhds hε)
  obtain ⟨s, hs⟩ := eventually_atTop.mp hsmall
  refine ⟨max s (D.anchor + 1), ?_⟩
  intro z hz hfar
  have hanchor : D.anchor + 1 ≤ z.re := (le_max_right _ _).trans hfar
  have hcw : S.scale * Q.width ≤ Real.pi / 8 := by
    have := S.pole_margin
    linarith
  have hzabs : |z.im| < Q.width := hz
  have hzscale : S.scale * |z.im| ≤ Real.pi / 4 := by
    have h := (mul_le_mul_of_nonneg_left hzabs.le S.scale_positive.le).trans hcw
    linarith [Real.pi_pos]
  have hsmall_im : c₀ * |(z - (D.anchor : ℂ)).im| < Real.pi / 2 := by
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
    have := mul_le_mul_of_nonneg_right hscale (abs_nonneg z.im)
    linarith [Real.pi_pos]
  have hpositive_re : 0 < (z - (D.anchor : ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  have hbump := norm_bumpC_decay hc₀ hsmall_im hpositive_re
  have hformula : I.test.value = iFun D S.scale c₀ I.coefficient
      I.evenCorrection I.oddCorrection := by
    funext w j
    exact I.formula w j
  have hnorm : ‖I.test.value z - (fun j => (b j : ℂ))‖ ≤ tailBound z.re := by
    rw [hformula]
    apply (pi_norm_le_iff_of_nonneg (by dsimp [tailBound]; positivity)).2
    intro j
    have h := norm_iFun_sub_germ_le D hc₀.le hscale I.coefficient
      I.evenCorrection I.oddCorrection j hzscale
    refine h.trans ?_
    have hb := mul_le_mul_of_nonneg_right hbump hK
    simpa only [Complex.sub_re, Complex.ofReal_re] using hb
  exact lt_of_le_of_lt hnorm (hs z.re ((le_max_left _ _).trans hfar))

/-- A later ordinary room is reached by moving the start to the right;
the old finite formula and its full strip stay fixed. -/
theorem LowerJetInterpolant.uniform_strip_room {n : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} {S : OrdinaryInterpolationScheme Q}
    {D : OrdinaryInterpolationDatum Q} {c₀ : ℝ} (hc₀ : 0 < c₀) (hscale : c₀ ≤ S.scale)
    (I : LowerJetInterpolant Q D S.scale c₀ S.constant)
    (W : Set (ComplexSpace n)) (hW : IsOpen W) (hb : (fun j => (b j : ℂ)) ∈ W) :
    ∃ s : ℝ, ∀ z : ℂ, z ∈ interpolationStrip Q.width → s ≤ z.re → I.test.value z ∈ W := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW _ hb
  obtain ⟨s, hs⟩ := I.uniform_strip_return hc₀ hscale ε hε
  exact ⟨s, fun z hz hfar => hball (by
    simpa only [Metric.mem_ball, dist_eq_norm] using hs z hz hfar)⟩

#print axioms LowerJetInterpolant.uniform_strip_return
#print axioms LowerJetInterpolant.uniform_strip_room

end Hilbert16.Blueprint
