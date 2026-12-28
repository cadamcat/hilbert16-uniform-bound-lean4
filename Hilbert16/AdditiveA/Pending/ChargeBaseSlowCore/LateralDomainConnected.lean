import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
/-! # Connectedness of the lateral domain -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- A positive combination of two positive reals is positive. -/
private lemma lateralCombo_pos {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : 0 < u) (hv : 0 < v) : 0 < a * u + b * v := by
  obtain rfl : b = 1 - a := by linarith
  rcases le_total u v with h | h
  · nlinarith [mul_nonneg hb (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg ha (sub_nonneg.2 h)]

/-- The set of points `w` with `|re w| < F`, `|im w| < s (F - |re w|)` and
`c - t |re w| < σ im w` is preconnected when `σ = ±1` and `c < h₀ < s F`:
the set is star-shaped about the point with real part `0` and imaginary part `σ h₀`. -/
private lemma lateralCore_isPreconnected (F s c t h0 σ : ℝ) (hσσ : σ * σ = 1)
    (hσlo : -h0 ≤ σ * h0) (hσhi : σ * h0 ≤ h0) (hF : 0 < F)
    (hch : c < h0) (hhs : h0 < s * F) :
    IsPreconnected {w : ℂ | -F < w.re ∧ w.re < F ∧ |w.im| < s * (F - |w.re|) ∧
      c - t * |w.re| < σ * w.im} := by
  have hstar : StarConvex ℝ (⟨0, σ * h0⟩ : ℂ)
      {w : ℂ | -F < w.re ∧ w.re < F ∧ |w.im| < s * (F - |w.re|) ∧
        c - t * |w.re| < σ * w.im} := by
    intro w hw a b ha hb hab
    obtain ⟨hx1, hx2, hy, hc⟩ := hw
    have hbx : |b * w.re| = b * |w.re| := by rw [abs_mul, abs_of_nonneg hb]
    have hsumF : a * F + b * F = F := by rw [← add_mul, hab, one_mul]
    have hid : s * (F - b * |w.re|) = a * (s * F) + b * (s * (F - |w.re|)) := by
      linear_combination (-(s * F)) * hab
    have hsq : σ * (a * (σ * h0) + b * w.im) = a * h0 + σ * (b * w.im) := by
      linear_combination (a * h0) * hσσ
    have hc1 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    have hcomb := lateralCombo_pos ha hb hab (u := s * F - h0)
      (v := s * (F - |w.re|) - |w.im|) (by linarith) (by linarith)
    have hcomb2 := lateralCombo_pos ha hb hab (u := h0 - c)
      (v := σ * w.im - (c - t * |w.re|)) (by linarith) (by linarith)
    have hA1 : a * (-h0) ≤ a * (σ * h0) := mul_le_mul_of_nonneg_left hσlo ha
    have hA2 : a * (σ * h0) ≤ a * h0 := mul_le_mul_of_nonneg_left hσhi ha
    have hB1 : b * (-|w.im|) ≤ b * w.im := mul_le_mul_of_nonneg_left (neg_abs_le _) hb
    have hB2 : b * w.im ≤ b * |w.im| := mul_le_mul_of_nonneg_left (le_abs_self _) hb
    have hG1 := lateralCombo_pos ha hb hab hF (show (0:ℝ) < w.re + F by linarith)
    have hG2 := lateralCombo_pos ha hb hab hF (show (0:ℝ) < F - w.re by linarith)
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul, mul_zero, zero_add]
    rw [hbx, hsq]
    refine ⟨by linarith, by linarith, ?_, by linarith⟩
    rw [abs_lt]
    constructor <;> linarith
  have hz : (⟨0, σ * h0⟩ : ℂ) ∈
      {w : ℂ | -F < w.re ∧ w.re < F ∧ |w.im| < s * (F - |w.re|) ∧
        c - t * |w.re| < σ * w.im} := by
    have hsq0 : σ * (σ * h0) = h0 := by linear_combination h0 * hσσ
    refine ⟨?_, ?_, ?_, ?_⟩
    · show -F < 0
      linarith
    · show (0:ℝ) < F
      exact hF
    · show |σ * h0| < s * (F - |(0:ℝ)|)
      rw [abs_zero, sub_zero, abs_lt]
      constructor <;> linarith
    · show c - t * |(0:ℝ)| < σ * (σ * h0)
      rw [abs_zero, mul_zero, sub_zero, hsq0]
      exact hch
  exact (hstar.isPathConnected hz).isConnected.isPreconnected

/-- The lateral polygon with the orientation sign `σ` written in its last condition. -/
private lemma lateralPolygon_eq (factor slope obstacle tilt q R : ℝ) (upper : Bool) (σ : ℝ)
    (hσ : ∀ w : ℂ, (if upper then w.im else -w.im) = σ * w.im) :
    additivePolygon factor slope obstacle tilt q R upper =
      {w : ℂ | -(factor * R) < w.re ∧ w.re < factor * R ∧
        |w.im| < slope * (factor * R - |w.re|) ∧ obstacle * q - tilt * |w.re| < σ * w.im} := by
  ext w
  simp only [additivePolygon, Set.mem_ofPred_eq, neg_mul, hσ w]

/-- The lateral polygon is preconnected. -/
private lemma lateralPolygon_isPreconnected (factor slope obstacle tilt q R : ℝ) (upper : Bool)
    (hs : 0 < slope) (hF : 0 < factor * R) (hc0 : 0 ≤ obstacle * q)
    (hcs : obstacle * q < slope * (factor * R)) :
    IsPreconnected (additivePolygon factor slope obstacle tilt q R upper) := by
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = if upper then 1 else -1 := ⟨_, rfl⟩
  have hσ' : ∀ w : ℂ, (if upper then w.im else -w.im) = σ * w.im := by
    intro w
    subst hσdef
    cases upper <;> simp
  have hσ : σ = 1 ∨ σ = -1 := by
    subst hσdef
    cases upper <;> simp
  have hσσ : σ * σ = 1 := by
    rcases hσ with rfl | rfl <;> norm_num
  have hsF : 0 < slope * (factor * R) := mul_pos hs hF
  obtain ⟨h0, hh0⟩ : ∃ h0 : ℝ, h0 = (obstacle * q + slope * (factor * R)) / 2 := ⟨_, rfl⟩
  have hch : obstacle * q < h0 := by rw [hh0]; linarith
  have hhs : h0 < slope * (factor * R) := by rw [hh0]; linarith
  have hh0nn : 0 ≤ h0 := by rw [hh0]; linarith
  have hσlo : -h0 ≤ σ * h0 := by rcases hσ with rfl | rfl <;> linarith
  have hσhi : σ * h0 ≤ h0 := by rcases hσ with rfl | rfl <;> linarith
  rw [lateralPolygon_eq factor slope obstacle tilt q R upper σ hσ']
  exact lateralCore_isPreconnected (factor * R) slope (obstacle * q) tilt h0 σ hσσ hσlo hσhi
    hF hch hhs

/-- A real point `x` with `|x| < factor R` and `obstacle q < tilt |x|` lies in the lateral polygon. -/
private lemma lateralPolygon_real_mem (factor slope obstacle tilt q R : ℝ) (upper : Bool)
    (hs : 0 < slope) (x : ℝ) (hx : |x| < factor * R) (hc : obstacle * q < tilt * |x|) :
    ((x : ℝ) : ℂ) ∈ additivePolygon factor slope obstacle tilt q R upper := by
  have hx' := abs_lt.1 hx
  unfold additivePolygon
  simp only [Set.mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
  refine ⟨by linarith [hx'.1], hx'.2, mul_pos hs (by linarith), ?_⟩
  split_ifs <;> linarith

/-- The extended lateral polygon is preconnected.
Proof sketch: for `upper` (the other side by reflection `im ↦ -im`): the polygon is the union of its parts `re ≥ 0` and `re ≤ 0`;
over each fixed `re` with `|re| < factor R` it is an open vertical interval (`max (-slope (factor R - |re|), obstacle q - tilt |re|)
< im < slope (factor R - |re|)`, nonempty since `obstacle q < tilt factor R/4·…`, `4 q < R`, `8 < factor`, `obstacle < tilt/4`),
and the point `i · (obstacle q + slope factor R)/2` lies on every such interval's vertical line `re = 0` and is joined to each
point by a horizontal-then-vertical path at the height `h(re)` that varies continuously; equivalently show every point is
joined to `p₀ := i (obstacle q + slope factor R) / 2` by a path (`JoinedIn`) and use `IsPathConnected.isConnected`. Each vertex
disk meets the polygon (it contains points `±(factor R - ε)` near the real axis, which are in the polygon for small `ε`:
`tilt (factor R - ε) > obstacle q`), so the union is preconnected (`IsPreconnected.union`).
Source: `06-additive.tex:193–213`. -/
theorem isPreconnected_lateralDomain (G : AdditiveLateralGeometry) (upper : Bool) {q R : ℝ}
    (hq : G.threshold < q) (hR : 4 * q < R) : IsPreconnected (G.domain upper q R) := by
  have hq1 : 1 < q := lt_trans G.threshold_large hq
  have hq0 : 0 < q := by linarith
  have hR0 : 0 < R := by linarith
  have hF8 : 8 * R < G.factor * R := by nlinarith [G.factor_large]
  have hF0 : 0 < G.factor * R := by linarith
  have hs0 : 0 < G.slope := by linarith [G.slope_large]
  have hob0 : 0 < G.obstacle := G.obstacle_positive
  have htilt0 : 0 < G.tilt := G.tilt_positive
  have hob1 : G.obstacle < 1 := by linarith [G.obstacle_small, G.tilt_small]
  have hc0 : 0 ≤ G.obstacle * q := (mul_pos hob0 hq0).le
  have hcq : G.obstacle * q < q := mul_lt_of_lt_one_left hq0 hob1
  have hqF : q < G.factor * R := by linarith
  have hcs : G.obstacle * q < G.slope * (G.factor * R) :=
    lt_trans (lt_trans hcq hqF) (lt_mul_of_one_lt_left hF0 (by linarith [G.slope_large]))
  have hε0 : 0 < G.vertexRadius := G.vertexRadius_positive
  have hε1 : G.vertexRadius < 1 / 8 := G.vertexRadius_small
  have hpos : 0 < G.factor * R - G.vertexRadius / 2 := by linarith
  have hδ : 0 < G.vertexRadius / 2 := by linarith
  have hcT : G.obstacle * q < G.tilt * (G.factor * R - G.vertexRadius / 2) := by
    have hqF4 : q < 4 * (G.factor * R - G.vertexRadius / 2) := by linarith
    have h1 : G.obstacle * q < G.tilt / 4 * q := mul_lt_mul_of_pos_right G.obstacle_small hq0
    nlinarith [mul_lt_mul_of_pos_left hqF4 htilt0]
  have hP := lateralPolygon_isPreconnected G.factor G.slope G.obstacle G.tilt q R upper hs0 hF0
    hc0 hcs
  have hB1 : IsPreconnected (Metric.ball (-(G.factor * R : ℝ) : ℂ) G.vertexRadius) :=
    (convex_ball _ _).isPreconnected
  have hB2 : IsPreconnected (Metric.ball ((G.factor * R : ℝ) : ℂ) G.vertexRadius) :=
    (convex_ball _ _).isPreconnected
  have hp1P : ((-(G.factor * R - G.vertexRadius / 2) : ℝ) : ℂ) ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper :=
    lateralPolygon_real_mem G.factor G.slope G.obstacle G.tilt q R upper hs0 _
      (by rw [abs_neg, abs_of_pos hpos]; linarith)
      (by rw [abs_neg, abs_of_pos hpos]; exact hcT)
  have hp2P : ((G.factor * R - G.vertexRadius / 2 : ℝ) : ℂ) ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper :=
    lateralPolygon_real_mem G.factor G.slope G.obstacle G.tilt q R upper hs0 _
      (by rw [abs_of_pos hpos]; linarith) (by rw [abs_of_pos hpos]; exact hcT)
  have hp1B : ((-(G.factor * R - G.vertexRadius / 2) : ℝ) : ℂ) ∈
      Metric.ball (-(G.factor * R : ℝ) : ℂ) G.vertexRadius := by
    rw [Metric.mem_ball, dist_eq_norm]
    have e : ((-(G.factor * R - G.vertexRadius / 2) : ℝ) : ℂ) - (-(G.factor * R : ℝ) : ℂ) =
        ((G.vertexRadius / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    linarith
  have hp2B : ((G.factor * R - G.vertexRadius / 2 : ℝ) : ℂ) ∈
      Metric.ball ((G.factor * R : ℝ) : ℂ) G.vertexRadius := by
    rw [Metric.mem_ball, dist_eq_norm]
    have e : ((G.factor * R - G.vertexRadius / 2 : ℝ) : ℂ) - ((G.factor * R : ℝ) : ℂ) =
        -((G.vertexRadius / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    linarith
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
  exact IsPreconnected.union' ⟨_, Or.inl hp2P, hp2B⟩
    (IsPreconnected.union' ⟨_, hp1P, hp1B⟩ hP hB1) hB2

end Hilbert16.AdditiveA
