import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.LateralDomainConnected
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.LateralDomainMono
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
/-! # The lateral logarithms of two inner moduli -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Sign of the imaginary part on the chosen side, as a real factor. -/
private lemma congr_sign_cond (upper : Bool) (w : ℂ) :
    (if upper then w.im else -w.im) = (if upper then (1 : ℝ) else -1) * w.im := by
  cases upper <;> simp

private lemma congr_sign_sq (upper : Bool) :
    (if upper then (1 : ℝ) else -1) * (if upper then (1 : ℝ) else -1) = 1 := by
  cases upper <;> norm_num

/-- A combination of two positive numbers with nonnegative weights summing to one is positive. -/
private lemma congr_convex_pos {a b L M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hL : 0 < L) (hM : 0 < M) : 0 < a * L + b * M := by
  rcases ha.lt_or_eq with ha' | ha'
  · nlinarith [mul_pos ha' hL, mul_nonneg hb hM.le]
  · have hb' : b = 1 := by linarith
    rw [← ha', hb']
    linarith

private lemma congr_mem_polygon (factor slope obstacle tilt q R : ℝ) (upper : Bool) (z : ℂ) :
    z ∈ additivePolygon factor slope obstacle tilt q R upper ↔
      (-factor * R < z.re ∧ z.re < factor * R ∧ |z.im| < slope * (factor * R - |z.re|) ∧
        obstacle * q - tilt * |z.re| < (if upper then z.im else -z.im)) := Iff.rfl

private lemma congr_mem_domain (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) (z : ℂ) :
    z ∈ G.domain upper q R ↔
      ((z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∨
          z ∈ Metric.ball (-(G.factor * R : ℝ) : ℂ) G.vertexRadius) ∨
        z ∈ Metric.ball ((G.factor * R : ℝ) : ℂ) G.vertexRadius) := Iff.rfl

/-- The lateral domain shrinks as the inner modulus grows. -/
private lemma congr_domain_mono (G : AdditiveLateralGeometry) (upper : Bool) {q₁ q₂ R : ℝ}
    (hq : q₁ ≤ q₂) : G.domain upper q₂ R ⊆ G.domain upper q₁ R := by
  intro z hz
  rw [congr_mem_domain] at hz ⊢
  rcases hz with (hP | hB₁) | hB₂
  · rw [congr_mem_polygon] at hP
    obtain ⟨h1, h2, h3, h4⟩ := hP
    have hmono : G.obstacle * q₁ ≤ G.obstacle * q₂ :=
      mul_le_mul_of_nonneg_left hq G.obstacle_positive.le
    exact Or.inl (Or.inl ((congr_mem_polygon _ _ _ _ _ _ _ _).2 ⟨h1, h2, h3, by linarith⟩))
  · exact Or.inl (Or.inr hB₁)
  · exact Or.inr hB₂

/-- The lateral domain is open. -/
private lemma congr_domain_isOpen (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) :
    IsOpen (G.domain upper q R) := by
  have hcond : Continuous fun w : ℂ => (if upper then w.im else -w.im) := by
    cases upper <;> simp <;> fun_prop
  have hP : IsOpen (additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) := by
    have e : additivePolygon G.factor G.slope G.obstacle G.tilt q R upper =
        ({w : ℂ | -G.factor * R < w.re} ∩ {w : ℂ | w.re < G.factor * R}) ∩
          ({w : ℂ | |w.im| < G.slope * (G.factor * R - |w.re|)} ∩
            {w : ℂ | G.obstacle * q - G.tilt * |w.re| < (if upper then w.im else -w.im)}) := by
      ext w
      simp only [congr_mem_polygon, mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rw [e]
    refine IsOpen.inter (IsOpen.inter ?_ ?_) (IsOpen.inter ?_ ?_)
    · exact isOpen_lt continuous_const Complex.continuous_re
    · exact isOpen_lt Complex.continuous_re continuous_const
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · exact isOpen_lt (by fun_prop) hcond
  exact (hP.union Metric.isOpen_ball).union Metric.isOpen_ball

/-- Core real inequalities: a convex combination of a point `y` of the polygon and the centre
`0 + σ c i` (with `c = slope * factor * R / 2`) stays in the polygon. -/
private lemma congr_core (factor slope obstacle tilt q R σ a b x u : ℝ)
    (hσ : σ * σ = 1) (hf : 8 < factor) (hs : 2 < slope) (hR : 0 < R)
    (hc : obstacle * q < slope * factor * R / 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx1 : -factor * R < x) (hx2 : x < factor * R)
    (hu : |u| < slope * (factor * R - |x|)) (hox : obstacle * q - tilt * |x| < σ * u) :
    -factor * R < b * x ∧ b * x < factor * R ∧
      |a * (σ * (slope * factor * R / 2)) + b * u| < slope * (factor * R - |b * x|) ∧
      obstacle * q - tilt * |b * x| < σ * (a * (σ * (slope * factor * R / 2)) + b * u) := by
  have hfR : 0 < factor * R := mul_pos (by linarith) hR
  have hsfR : 0 < slope * factor * R := mul_pos (mul_pos (by linarith) (by linarith)) hR
  have hcpos : 0 < slope * factor * R / 2 := by linarith
  have hcs : slope * factor * R / 2 < slope * (factor * R) := by
    have : slope * (factor * R) = slope * factor * R := by ring
    linarith
  have hσa : |σ| = 1 := by
    rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
  have hab' : a = 1 - b := by linarith
  subst hab'
  have hxb : |b * x| = b * |x| := by rw [abs_mul, abs_of_nonneg hb]
  rw [hxb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congr_convex_pos (L := factor * R) (M := x + factor * R) ha hb (by ring) hfR
      (by linarith)
    linarith
  · have h := congr_convex_pos (L := factor * R) (M := factor * R - x) ha hb (by ring) hfR
      (by linarith)
    linarith
  · have h1 : |(1 - b) * (σ * (slope * factor * R / 2)) + b * u| ≤
        (1 - b) * (slope * factor * R / 2) + b * |u| := by
      calc |(1 - b) * (σ * (slope * factor * R / 2)) + b * u|
          ≤ |(1 - b) * (σ * (slope * factor * R / 2))| + |b * u| := abs_add_le _ _
        _ = (1 - b) * (slope * factor * R / 2) + b * |u| := by
          rw [abs_mul, abs_mul, abs_mul, hσa, abs_of_nonneg ha, abs_of_nonneg hb,
            abs_of_pos hcpos]
          ring
    have hL : 0 < slope * (factor * R) - slope * factor * R / 2 := by linarith
    have hM : 0 < slope * (factor * R - |x|) - |u| := by linarith
    have h2 := congr_convex_pos ha hb (by ring) hL hM
    linarith
  · have e : σ * ((1 - b) * (σ * (slope * factor * R / 2)) + b * u) =
        (1 - b) * (slope * factor * R / 2) + b * σ * u := by
      linear_combination ((1 - b) * (slope * factor * R / 2)) * hσ
    rw [e]
    have hL : 0 < slope * factor * R / 2 - obstacle * q := by linarith
    have hM : 0 < σ * u - (obstacle * q - tilt * |x|) := by linarith
    have h3 := congr_convex_pos ha hb (by ring) hL hM
    linarith

/-- Every segment from the centre `0 + σ c i` (`c = slope * factor * R / 2`) to a point of the
polygon lies in the polygon. -/
private lemma congr_polygon_segment (G : AdditiveLateralGeometry) (upper : Bool) {q R : ℝ}
    (hq : 0 < q) (hqR : q < R) {y : ℂ}
    (hy : y ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) :
    segment ℝ (⟨0, (if upper then (1 : ℝ) else -1) * (G.slope * G.factor * R / 2)⟩ : ℂ) y ⊆
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
  have hR : 0 < R := lt_trans hq hqR
  have ho1 : G.obstacle < 1 := by linarith [G.obstacle_small, G.tilt_small]
  have hc : G.obstacle * q < G.slope * G.factor * R / 2 := by
    have h1 : G.obstacle * q < q := by nlinarith
    have hsf : 16 < G.slope * G.factor := by nlinarith [G.slope_large, G.factor_large]
    have h2 : R < G.slope * G.factor * R / 2 := by
      have := mul_lt_mul_of_pos_right hsf hR
      linarith
    linarith
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  obtain ⟨hy1, hy2, hy3, hy4⟩ := (congr_mem_polygon _ _ _ _ _ _ _ _).1 hy
  rw [congr_sign_cond upper] at hy4
  rw [congr_mem_polygon, congr_sign_cond upper]
  have key := congr_core G.factor G.slope G.obstacle G.tilt q R (if upper then (1 : ℝ) else -1)
    a b y.re y.im (congr_sign_sq upper) G.factor_large G.slope_large hR hc
    ha hb hab hy1 hy2 hy3 hy4
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    mul_zero, zero_add]
  exact key

/-- The extended polygon without its vertex disks is preconnected (it is star-shaped). -/
private lemma congr_polygon_isPreconnected (G : AdditiveLateralGeometry) (upper : Bool) {q R : ℝ}
    (hq : G.threshold < q) (hR : 4 * q < R) :
    IsPreconnected (additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) := by
  have hq0 : 0 < q := by linarith [G.threshold_large]
  have hqR : q < R := by linarith
  refine isPreconnected_of_forall
    (⟨0, (if upper then (1 : ℝ) else -1) * (G.slope * G.factor * R / 2)⟩ : ℂ) ?_
  intro y hy
  exact ⟨segment ℝ _ y, congr_polygon_segment G upper hq0 hqR hy, left_mem_segment ℝ _ y,
    right_mem_segment ℝ _ y, (convex_segment _ _).isPreconnected⟩

/-- The lateral domain is preconnected: the polygon, then the two vertex disks, each meeting it. -/
private lemma congr_domain_isPreconnected (G : AdditiveLateralGeometry) (upper : Bool) {q R : ℝ}
    (hq : G.threshold < q) (hR : 4 * q < R) : IsPreconnected (G.domain upper q R) := by
  have hq1 := G.threshold_large
  have hq0 : 0 < q := by linarith
  have hR0 : 0 < R := by linarith
  have hfR : 8 * R < G.factor * R := mul_lt_mul_of_pos_right G.factor_large hR0
  have hr := G.vertexRadius_positive
  have hr8 := G.vertexRadius_small
  have hx : 0 < G.factor * R - G.vertexRadius / 2 := by linarith
  have habs : |G.factor * R - G.vertexRadius / 2| = G.factor * R - G.vertexRadius / 2 :=
    abs_of_pos hx
  have hobs : G.obstacle * q < G.tilt * (G.factor * R - G.vertexRadius / 2) := by
    have h1 : G.obstacle * q < G.tilt / 4 * q := mul_lt_mul_of_pos_right G.obstacle_small hq0
    have h2 : G.tilt / 4 * q < G.tilt * (G.factor * R - G.vertexRadius / 2) := by
      have hk : 0 < G.factor * R - G.vertexRadius / 2 - q / 4 := by linarith
      nlinarith [mul_pos G.tilt_positive hk]
    linarith
  have hz₂P : (((G.factor * R - G.vertexRadius / 2 : ℝ)) : ℂ) ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
    rw [congr_mem_polygon]
    simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, habs, neg_zero, ite_self]
    refine ⟨by linarith, by linarith, ?_, by linarith⟩
    nlinarith [G.slope_large]
  have hz₁P : (((-(G.factor * R - G.vertexRadius / 2) : ℝ)) : ℂ) ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
    rw [congr_mem_polygon]
    simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, abs_neg, habs, neg_zero, ite_self]
    refine ⟨by linarith, by linarith, ?_, by linarith⟩
    nlinarith [G.slope_large]
  have hz₁B : (((-(G.factor * R - G.vertexRadius / 2) : ℝ)) : ℂ) ∈
      Metric.ball (-(G.factor * R : ℝ) : ℂ) G.vertexRadius := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have : (((-(G.factor * R - G.vertexRadius / 2) : ℝ)) : ℂ) - (-(G.factor * R : ℝ) : ℂ) =
        ((G.vertexRadius / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hz₂B : (((G.factor * R - G.vertexRadius / 2 : ℝ)) : ℂ) ∈
      Metric.ball ((G.factor * R : ℝ) : ℂ) G.vertexRadius := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have : (((G.factor * R - G.vertexRadius / 2 : ℝ)) : ℂ) - ((G.factor * R : ℝ) : ℂ) =
        ((-(G.vertexRadius / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hPB₁ : IsPreconnected
      (additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∪
        Metric.ball (-(G.factor * R : ℝ) : ℂ) G.vertexRadius) :=
    IsPreconnected.union _ hz₁P hz₁B (congr_polygon_isPreconnected G upper hq hR)
      (convex_ball _ _).isPreconnected
  exact IsPreconnected.union _ (Or.inl hz₂P) hz₂B hPB₁ (convex_ball _ _).isPreconnected

/-- The lateral logarithms of two inner moduli with the same outer modulus agree on the smaller domain.
Proof sketch: on the open set `G.domain upper q₂ R₀` (`isOpen` of the extended polygon: open conditions and open balls) both are
differentiable with derivative `ζ⁻¹` (`G.derivative`; `lateralDomain_mono`), so their difference has derivative `0`; the domain is
preconnected (`isPreconnected_lateralDomain`), so the difference is constant (`IsOpen.is_const_of_deriv_eq_zero` or
`IsPreconnected.constant_of_mapsTo` with `HasDerivAt`); at the real point `w := (q₂ + R₀)/2 ∈ Icc q₂ R₀` both are `Real.log w`
(`G.radial_logarithm`; `w` lies in the domain: `G.radial_room`). Source: `06-additive.tex:193–228`. -/
theorem lateral_logarithm_congr (G : AdditiveLateralGeometry) (upper : Bool) {q₁ q₂ R₀ : ℝ}
    (h₁ : G.threshold < q₁) (h₁R : 4 * q₁ < R₀) (h₂ : G.threshold < q₂) (h₂R : 4 * q₂ < R₀) (hq : q₁ ≤ q₂) :
    ∀ ζ ∈ G.domain upper q₂ R₀, G.logarithm upper q₁ R₀ ζ = G.logarithm upper q₂ R₀ ζ := by
  intro ζ hζ
  have hDopen := congr_domain_isOpen G upper q₂ R₀
  have hDconn := congr_domain_isPreconnected G upper h₂ h₂R
  have hsub : G.domain upper q₂ R₀ ⊆ G.domain upper q₁ R₀ := congr_domain_mono G upper hq
  have hderiv : ∀ z ∈ G.domain upper q₂ R₀,
      HasDerivAt (fun z => G.logarithm upper q₁ R₀ z - G.logarithm upper q₂ R₀ z) 0 z := by
    intro z hz
    have h1 := G.derivative upper q₁ R₀ z h₁ h₁R (hsub hz)
    have h2 := G.derivative upper q₂ R₀ z h₂ h₂R hz
    have h3 := h1.sub h2
    rw [sub_self] at h3
    exact h3
  have hdiff : DifferentiableOn ℂ
      (fun z => G.logarithm upper q₁ R₀ z - G.logarithm upper q₂ R₀ z) (G.domain upper q₂ R₀) :=
    fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn
      (deriv (fun z => G.logarithm upper q₁ R₀ z - G.logarithm upper q₂ R₀ z))
      0 (G.domain upper q₂ R₀) :=
    fun z hz => (hderiv z hz).deriv
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = (q₂ + R₀) / 2 := ⟨_, rfl⟩
  have hw₂ : w ∈ Icc q₂ R₀ := ⟨by linarith [G.threshold_large], by linarith [G.threshold_large]⟩
  have hw₁ : w ∈ Icc q₁ R₀ := ⟨by linarith [G.threshold_large], by linarith [G.threshold_large]⟩
  have hwD : (w : ℂ) ∈ G.domain upper q₂ R₀ := by
    rw [congr_mem_domain]
    exact Or.inl (Or.inl (G.radial_room upper q₂ R₀ w h₂ h₂R hw₂).1)
  have hfw : G.logarithm upper q₁ R₀ (w : ℂ) - G.logarithm upper q₂ R₀ (w : ℂ) = 0 := by
    rw [G.radial_logarithm upper q₁ R₀ w h₁ h₁R hw₁, G.radial_logarithm upper q₂ R₀ w h₂ h₂R hw₂,
      sub_self]
  have hconst := hDopen.is_const_of_deriv_eq_zero hDconn hdiff hzero hζ hwD
  exact sub_eq_zero.1 (hconst.trans hfw)

end Hilbert16.AdditiveA
