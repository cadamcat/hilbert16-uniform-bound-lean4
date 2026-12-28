import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.LateralLogCongr
import Hilbert16.AdditiveA.Pending.PolygonStar
import Hilbert16.AdditiveA.Pending.PrincipalLog
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # The slow profiles seen by two inner moduli -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- A convex combination of two strict inequalities is strict. -/
private lemma lateralProfiles_comb_lt {a b x y x' y' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx : x < x') (hy : y < y') :
    a * x + b * y < a * x' + b * y' := by
  rcases ha.eq_or_lt with h | h
  · obtain rfl : a = 0 := h.symm
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy
  · have h1 : a * x < a * x' := mul_lt_mul_of_pos_left hx h
    have h2 : b * y ≤ b * y' := mul_le_mul_of_nonneg_left hy.le hb
    linarith

/-- The polygon of a larger inner modulus lies in the polygon of a smaller one. -/
private lemma lateralProfiles_polygon_mono (G : AdditiveLateralGeometry) (upper : Bool)
    {q₁ q₂ R₀ : ℝ} (hq : q₁ ≤ q₂) :
    additivePolygon G.factor G.slope G.obstacle G.tilt q₂ R₀ upper ⊆
      additivePolygon G.factor G.slope G.obstacle G.tilt q₁ R₀ upper := by
  intro w hw
  simp only [additivePolygon, Set.mem_ofPred_eq] at hw ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hob : G.obstacle * q₁ ≤ G.obstacle * q₂ :=
    mul_le_mul_of_nonneg_left hq G.obstacle_positive.le
  exact ⟨h1, h2, h3, by linarith⟩

/-- The extended domain of a larger inner modulus lies in that of a smaller one. -/
private lemma lateralProfiles_domain_mono (G : AdditiveLateralGeometry) (upper : Bool)
    {q₁ q₂ R₀ : ℝ} (hq : q₁ ≤ q₂) : G.domain upper q₂ R₀ ⊆ G.domain upper q₁ R₀ := by
  intro w hw
  simp only [AdditiveLateralGeometry.domain, additiveExtendedPolygon, Set.mem_union] at hw ⊢
  rcases hw with (hw | hw) | hw
  · exact Or.inl (Or.inl (lateralProfiles_polygon_mono G upper hq hw))
  · exact Or.inl (Or.inr hw)
  · exact Or.inr hw

/-- The extended domain is open. -/
private lemma lateralProfiles_domain_isOpen (G : AdditiveLateralGeometry) (upper : Bool)
    {q R : ℝ} (hq : 0 < q) (hR : 4 * q < R) : IsOpen (G.domain upper q R) := by
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
  exact ((polygon_facts G upper hq hR).1.union Metric.isOpen_ball).union Metric.isOpen_ball

/-- The extended domain is preconnected: the polygon is star-shaped about its apex, and each vertex disk meets it. -/
private lemma lateralProfiles_domain_preconnected (G : AdditiveLateralGeometry) (upper : Bool)
    {q R : ℝ} (hq : G.threshold < q) (hR : 4 * q < R) :
    IsPreconnected (G.domain upper q R) := by
  have hqpos : 0 < q := by linarith [G.threshold_large]
  have hRpos : 0 < R := by linarith
  have hfpos : 0 < G.factor := by linarith [G.factor_large]
  have hspos : 0 < G.slope := by linarith [G.slope_large]
  have hFRpos : 0 < G.factor * R := mul_pos hfpos hRpos
  have h8R : 8 * R < G.factor * R := mul_lt_mul_of_pos_right G.factor_large hRpos
  obtain ⟨-, hcP, hPstar, -, -⟩ := polygon_facts G upper hqpos hR
  have hconnP : IsPreconnected (additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) := by
    have hstar : StarConvex ℝ (lateralApex upper * (q : ℂ))
        (additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) := by
      intro y hy a b ha hb hab
      have ha' : a = 1 - b := by linarith
      have heq : a • (lateralApex upper * (q : ℂ)) + b • y =
          lateralApex upper * (q : ℂ) + (b : ℂ) * (y - lateralApex upper * (q : ℂ)) := by
        rw [Complex.real_smul, Complex.real_smul, ha']
        push_cast
        ring
      rw [heq]
      exact hPstar y hy b ⟨hb, by linarith⟩
    exact (hstar.isPathConnected hcP).isConnected.isPreconnected
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = G.vertexRadius / 2 := ⟨_, rfl⟩
  have htpos : 0 < t := by linarith [G.vertexRadius_positive]
  have htv : t < G.vertexRadius := by linarith [G.vertexRadius_positive]
  have htsmall : t < 1 / 16 := by linarith [G.vertexRadius_small]
  have htFR : t < G.factor * R := by linarith [G.threshold_large]
  have hkey : G.obstacle * q < G.tilt * (G.factor * R - t) := by
    have h1 := mul_lt_mul_of_pos_right G.obstacle_small hqpos
    have h3 : q / 4 < G.factor * R - t := by linarith [G.threshold_large]
    have h2 := mul_lt_mul_of_pos_left h3 G.tilt_positive
    nlinarith
  have hp1P : ((-(G.factor * R) + t : ℝ) : ℂ) ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
    have habs : |-(G.factor * R) + t| = G.factor * R - t := by
      rw [abs_of_neg (by linarith)]
      ring
    simp only [additivePolygon, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im, abs_zero,
      habs]
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · have hsub : G.factor * R - (G.factor * R - t) = t := by ring
      rw [hsub]
      exact mul_pos hspos htpos
    · cases upper <;> simp <;> linarith
  have hp1B : ((-(G.factor * R) + t : ℝ) : ℂ) ∈
      Metric.ball (-(G.factor * R : ℝ) : ℂ) G.vertexRadius := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have e : ((-(G.factor * R) + t : ℝ) : ℂ) - (-(G.factor * R : ℝ) : ℂ) = ((t : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
    exact htv
  have hp2P : ((G.factor * R - t : ℝ) : ℂ) ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
    have habs : |G.factor * R - t| = G.factor * R - t := abs_of_pos (by linarith)
    simp only [additivePolygon, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im, abs_zero,
      habs]
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · have hsub : G.factor * R - (G.factor * R - t) = t := by ring
      rw [hsub]
      exact mul_pos hspos htpos
    · cases upper <;> simp <;> linarith
  have hp2B : ((G.factor * R - t : ℝ) : ℂ) ∈
      Metric.ball ((G.factor * R : ℝ) : ℂ) G.vertexRadius := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have e : ((G.factor * R - t : ℝ) : ℂ) - ((G.factor * R : ℝ) : ℂ) = ((-t : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos htpos]
    exact htv
  have hB1 : IsPreconnected (Metric.ball (-(G.factor * R : ℝ) : ℂ) G.vertexRadius) :=
    (convex_ball _ _).isPreconnected
  have hB2 : IsPreconnected (Metric.ball ((G.factor * R : ℝ) : ℂ) G.vertexRadius) :=
    (convex_ball _ _).isPreconnected
  have hPB1 := IsPreconnected.union _ hp1P hp1B hconnP hB1
  have hPB12 := IsPreconnected.union _ (Set.mem_union_left _ hp2P) hp2B hPB1 hB2
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
  exact hPB12

/-- The lateral logarithms of two inner moduli with the same outer modulus agree on the smaller domain. -/
private lemma lateralProfiles_log_congr (G : AdditiveLateralGeometry) (upper : Bool)
    {q₁ q₂ R₀ : ℝ} (h₁ : G.threshold < q₁) (h₁R : 4 * q₁ < R₀) (h₂ : G.threshold < q₂)
    (h₂R : 4 * q₂ < R₀) (hq : q₁ ≤ q₂) :
    ∀ ζ ∈ G.domain upper q₂ R₀, G.logarithm upper q₁ R₀ ζ = G.logarithm upper q₂ R₀ ζ := by
  have hq₂ : 0 < q₂ := by linarith [G.threshold_large]
  have hsub : G.domain upper q₂ R₀ ⊆ G.domain upper q₁ R₀ := lateralProfiles_domain_mono G upper hq
  have hdiff1 : DifferentiableOn ℂ (G.logarithm upper q₁ R₀) (G.domain upper q₂ R₀) :=
    ((G.analytic upper q₁ R₀ h₁ h₁R).mono hsub).differentiableOn
  have hdiff2 : DifferentiableOn ℂ (G.logarithm upper q₂ R₀) (G.domain upper q₂ R₀) :=
    ((G.analytic upper q₂ R₀ h₂ h₂R)).differentiableOn.mono (subset_refl _)
  have hderiv : (G.domain upper q₂ R₀).EqOn (deriv (G.logarithm upper q₁ R₀))
      (deriv (G.logarithm upper q₂ R₀)) := by
    intro w hw
    rw [(G.derivative upper q₁ R₀ w h₁ h₁R (hsub hw)).deriv,
      (G.derivative upper q₂ R₀ w h₂ h₂R hw).deriv]
  have hmid₂ : (q₂ + R₀) / 2 ∈ Icc q₂ R₀ := ⟨by linarith, by linarith⟩
  have hmid₁ : (q₂ + R₀) / 2 ∈ Icc q₁ R₀ := ⟨by linarith, by linarith⟩
  have hanch : G.logarithm upper q₁ R₀ (((q₂ + R₀) / 2 : ℝ) : ℂ) =
      G.logarithm upper q₂ R₀ (((q₂ + R₀) / 2 : ℝ) : ℂ) := by
    rw [G.radial_logarithm upper q₁ R₀ _ h₁ h₁R hmid₁,
      G.radial_logarithm upper q₂ R₀ _ h₂ h₂R hmid₂]
  have hanchD : (((q₂ + R₀) / 2 : ℝ) : ℂ) ∈ G.domain upper q₂ R₀ :=
    Or.inl (Or.inl (G.radial_room upper q₂ R₀ _ h₂ h₂R hmid₂).1)
  intro ζ hζ
  exact (IsOpen.eqOn_of_deriv_eq (lateralProfiles_domain_isOpen G upper hq₂ h₂R)
    (lateralProfiles_domain_preconnected G upper h₂ h₂R) hdiff1 hdiff2 hderiv hanchD hanch) hζ

/-- Points of two inner moduli (same outer modulus) with matching amplitudes see the same slow profiles on the smaller
domain.
Proof sketch: `lateralSlowProfiles` slot `i`: `a_i exp (e_i ℓ(ζ))` (positive weight) or `a_i exp (e_i (ℓ(ζ) - ℓ(z)))`. The lateral
logarithms at `ζ` agree (`lateral_logarithm_congr`), and at the inner clocks they are principal (`lateral_logarithm_eq_log`,
Pending/PrincipalLog.lean: `z_i` in the polygon — `innerRoom` — with `0 < re`). Positive slots by `hpos`; the others:
`a exp (e (ℓ - log z)) = (a exp (-e log z)) exp (e ℓ)` (`Complex.exp_add`, `mul_sub`) and `hneg`. Source: `06-additive.tex:193–228`. -/
theorem lateralProfiles_congr {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (upper : Bool)
    {q₁ q₂ R₀ : ℝ} (h₁ : L.geometry.threshold < q₁) (h₁R : 4 * q₁ < R₀) (h₂ : L.geometry.threshold < q₂)
    (h₂R : 4 * q₂ < R₀) (hq : q₁ ≤ q₂) {z₁ z₂ : ℂ}
    {a₁ a₂ : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz₁ : z₁ ∈ L.geometry.innerRoom upper q₁ R₀) (hz₂ : z₂ ∈ L.geometry.innerRoom upper q₂ R₀)
    (hre₁ : 0 < z₁.re) (hre₂ : 0 < z₂.re)
    (hpos : ∀ i : Fin (S.slow.count + 1), 0 < additiveSlowWeight S.slow i →
      a₁ (Fin.castAdd S.ordinaryDimension i) = a₂ (Fin.castAdd S.ordinaryDimension i))
    (hneg : ∀ i : Fin (S.slow.count + 1), ¬ 0 < additiveSlowWeight S.slow i →
      a₁ (Fin.castAdd S.ordinaryDimension i) * Complex.exp (-(additiveSlowWeight S.slow i : ℂ) * Complex.log z₁) =
        a₂ (Fin.castAdd S.ordinaryDimension i) * Complex.exp (-(additiveSlowWeight S.slow i : ℂ) * Complex.log z₂)) :
    ∀ ζ ∈ L.geometry.domain upper q₂ R₀,
      lateralSlowProfiles L.geometry S.slow upper q₁ R₀ (z₁, ζ, a₁) =
        lateralSlowProfiles L.geometry S.slow upper q₂ R₀ (z₂, ζ, a₂) := by
  intro ζ hζ
  have hlog₁ : L.geometry.logarithm upper q₁ R₀ z₁ = Complex.log z₁ :=
    lateral_logarithm_eq_log L.geometry upper h₁ h₁R hz₁.1 (Or.inl hre₁)
  have hlog₂ : L.geometry.logarithm upper q₂ R₀ z₂ = Complex.log z₂ :=
    lateral_logarithm_eq_log L.geometry upper h₂ h₂R hz₂.1 (Or.inl hre₂)
  have hcongr : L.geometry.logarithm upper q₁ R₀ ζ = L.geometry.logarithm upper q₂ R₀ ζ :=
    lateralProfiles_log_congr L.geometry upper h₁ h₁R h₂ h₂R hq ζ hζ
  funext i
  dsimp only [lateralSlowProfiles]
  by_cases hw : 0 < additiveSlowWeight S.slow i
  · rw [if_pos hw, if_pos hw, hcongr, hpos i hw]
  · rw [if_neg hw, if_neg hw, hcongr, hlog₁, hlog₂]
    have hn := hneg i hw
    set w : ℂ := ((additiveSlowWeight S.slow i : ℚ) : ℂ) with hwdef
    set E : ℂ := L.geometry.logarithm upper q₂ R₀ ζ with hEdef
    have e1 : Complex.exp (w * (E - Complex.log z₁)) =
        Complex.exp (-w * Complex.log z₁) * Complex.exp (w * E) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have e2 : Complex.exp (w * (E - Complex.log z₂)) =
        Complex.exp (-w * Complex.log z₂) * Complex.exp (w * E) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [e1, e2]
    linear_combination (Complex.exp (w * E)) * hn

end Hilbert16.AdditiveA
